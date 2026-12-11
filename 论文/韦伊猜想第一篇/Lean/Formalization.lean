import Mathlib

namespace PaperExtension

def node_n0008_frobeniusWeightBound
    (fieldSize : ℝ) (weight : ℕ)
    (eigenvalue : ℂ) : Prop :=
  ‖eigenvalue‖ ^ 2 = fieldSize ^ weight

end PaperExtension

namespace PaperProgress

theorem frobeniusNorm_eq_sqrtWeight
    (fieldSize : ℝ) (weight : ℕ) (eigenvalue : ℂ)
    (hbound : PaperExtension.node_n0008_frobeniusWeightBound
      fieldSize weight eigenvalue) :
    ‖eigenvalue‖ = Real.sqrt (fieldSize ^ weight) := by
  change ‖eigenvalue‖ ^ 2 = fieldSize ^ weight at hbound
  rw [← hbound, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg eigenvalue)]

end PaperProgress

namespace PaperProgress

theorem frobeniusEigenvalue_nonzero
    (fieldSize : ℝ) (hfield : 0 < fieldSize)
    (weight : ℕ) (eigenvalue : ℂ)
    (hbound : PaperExtension.node_n0008_frobeniusWeightBound
      fieldSize weight eigenvalue) :
    eigenvalue ≠ 0 := by
  intro hzero
  subst eigenvalue
  change ‖(0 : ℂ)‖ ^ 2 = fieldSize ^ weight at hbound
  have hpositive := pow_pos hfield weight
  simp at hbound
  linarith

end PaperProgress

namespace PaperProgress

theorem frobeniusWeightBound_mul
    (fieldSize : ℝ) (firstWeight secondWeight : ℕ)
    (firstEigenvalue secondEigenvalue : ℂ)
    (hfirst : PaperExtension.node_n0008_frobeniusWeightBound
      fieldSize firstWeight firstEigenvalue)
    (hsecond : PaperExtension.node_n0008_frobeniusWeightBound
      fieldSize secondWeight secondEigenvalue) :
    PaperExtension.node_n0008_frobeniusWeightBound
      fieldSize (firstWeight + secondWeight)
      (firstEigenvalue * secondEigenvalue) := by
  change ‖firstEigenvalue * secondEigenvalue‖ ^ 2 =
    fieldSize ^ (firstWeight + secondWeight)
  rw [norm_mul, mul_pow, pow_add]
  change ‖firstEigenvalue‖ ^ 2 = fieldSize ^ firstWeight at hfirst
  change ‖secondEigenvalue‖ ^ 2 = fieldSize ^ secondWeight at hsecond
  rw [hfirst, hsecond]

end PaperProgress

namespace PaperProgress

theorem frobenius_normalized_eigenvalue_unit_norm
    (fieldSize : ℝ) (hfield : 0 < fieldSize)
    (weight : ℕ) (eigenvalue : ℂ)
    (hbound : PaperExtension.node_n0008_frobeniusWeightBound
      fieldSize weight eigenvalue) :
    ‖eigenvalue / (Real.sqrt (fieldSize ^ weight) : ℂ)‖ = 1 := by
  have hroot : 0 < Real.sqrt (fieldSize ^ weight) :=
    Real.sqrt_pos.2 (pow_pos hfield weight)
  rw [norm_div, frobeniusNorm_eq_sqrtWeight fieldSize weight eigenvalue hbound]
  simp [Complex.norm_real, abs_of_pos hroot, ne_of_gt hroot]

end PaperProgress

namespace PaperProgress

theorem frobeniusTrace_norm_bound
    (fieldSize : ℝ) (weight count : ℕ)
    (eigenvalue : Fin count → ℂ)
    (hweight : ∀ i, PaperExtension.node_n0008_frobeniusWeightBound
      fieldSize weight (eigenvalue i)) :
    ‖∑ i : Fin count, eigenvalue i‖ ≤
      (count : ℝ) * Real.sqrt (fieldSize ^ weight) := by
  calc
    ‖∑ i : Fin count, eigenvalue i‖ ≤
        ∑ i : Fin count, ‖eigenvalue i‖ := norm_sum_le _ _
    _ = ∑ _i : Fin count, Real.sqrt (fieldSize ^ weight) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact frobeniusNorm_eq_sqrtWeight
        fieldSize weight (eigenvalue i) (hweight i)
    _ = (count : ℝ) * Real.sqrt (fieldSize ^ weight) := by simp

end PaperProgress

noncomputable section

open scoped BigOperators
open PowerSeries Polynomial

namespace Weil

abbrev PS := PowerSeries ℂ

def geom (lam : ℂ) : PS := PowerSeries.mk fun n => lam ^ n

@[simp] theorem coeff_geom (lam : ℂ) (n : ℕ) : PowerSeries.coeff n (geom lam) = lam ^ n := by
  rw [geom, PowerSeries.coeff_mk]

@[simp] theorem constantCoeff_geom (lam : ℂ) : PowerSeries.constantCoeff (geom lam) = 1 := by
  simp [geom, PowerSeries.constantCoeff_mk]

theorem geom_eq_rescale (lam : ℂ) :
    geom lam = PowerSeries.rescale lam (PowerSeries.mk fun _ => (1 : ℂ)) := by
  rw [PowerSeries.rescale_mk, geom]
  congr 1
  funext n
  simp

theorem one_sub_C_mul_geom (lam : ℂ) :
    (1 - PowerSeries.C lam * PowerSeries.X : PS) * geom lam = 1 := by
  have h1 : (PowerSeries.mk (fun _ => (1 : ℂ)) : PS) * (1 - PowerSeries.X) = 1 :=
    PowerSeries.mk_one_mul_one_sub_eq_one ℂ
  have h2 := congrArg (PowerSeries.rescale lam) h1
  rw [map_mul, map_one, map_sub, map_one, PowerSeries.rescale_X] at h2
  rw [geom_eq_rescale, mul_comm]
  exact h2

theorem C_mul_X_mul_geom (lam : ℂ) :
    (PowerSeries.C lam * PowerSeries.X : PS) * geom lam = geom lam - 1 := by
  have h : (PowerSeries.C lam * PowerSeries.X : PS) * geom lam
      = (1 - (1 - PowerSeries.C lam * PowerSeries.X : PS)) * geom lam := by ring
  rw [h, sub_mul, one_mul, one_sub_C_mul_geom]

def traceSeries {k : ℕ} (lam : Fin k → ℂ) : PS :=
  ∑ i, (geom (lam i) - 1)

theorem coeff_traceSeries {k : ℕ} (lam : Fin k → ℂ) (n : ℕ) :
    PowerSeries.coeff n (traceSeries lam) = if n = 0 then 0 else ∑ i, lam i ^ n := by
  unfold traceSeries
  rw [map_sum (PowerSeries.coeff n)]
  by_cases hn : n = 0
  · subst hn
    rw [if_pos rfl]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp [map_sub, coeff_geom, PowerSeries.coeff_one]
  · rw [if_neg hn]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sub, coeff_geom, PowerSeries.coeff_one]
    simp [hn]

theorem constantCoeff_traceSeries {k : ℕ} (lam : Fin k → ℂ) :
    PowerSeries.constantCoeff (traceSeries lam) = 0 := by
  unfold traceSeries
  rw [map_sum]
  exact Finset.sum_eq_zero fun i _ => by
    simp [map_sub]

def eigPolynomial {k : ℕ} (lam : Fin k → ℂ) : PS :=
  ∏ i, (1 - PowerSeries.C (lam i) * PowerSeries.X : PS)

theorem eigPolynomial_eq_prod_finset {k : ℕ} (lam : Fin k → ℂ) :
    eigPolynomial lam = ∏ i ∈ Finset.univ, (1 - PowerSeries.C (lam i) * PowerSeries.X : PS) := by
  rw [eigPolynomial]

theorem eigenvalue_log_deriv :
    ∀ (k : ℕ) (lam : Fin k → ℂ),
      -PowerSeries.X * PowerSeries.derivative (eigPolynomial lam)
        = eigPolynomial lam * traceSeries lam := by
  intro k
  induction k with
  | zero =>
    intro lam
    have h0 : traceSeries lam = 0 := by
      rw [traceSeries, Finset.univ_eq_empty, Finset.sum_empty]
    rw [eigPolynomial, Finset.univ_eq_empty, Finset.prod_empty, h0, mul_zero]
    simp
  | succ k ih =>
    intro lam
    set a : ℂ := lam (Fin.last k) with ha
    set lam' : Fin k → ℂ := fun i => lam i.castSucc with hlam'
    have hprod : eigPolynomial lam
        = eigPolynomial lam' * (1 - PowerSeries.C a * PowerSeries.X : PS) := by
      rw [eigPolynomial, eigPolynomial, Fin.prod_univ_castSucc]
    have htrace : traceSeries lam = traceSeries lam' + (geom a - 1) := by
      unfold traceSeries
      rw [Fin.sum_univ_castSucc]
    rw [hprod, htrace]
    set P : PS := eigPolynomial lam' with hP
    set F : PS := 1 - PowerSeries.C a * PowerSeries.X with hF
    set S : PS := traceSeries lam' with hS
    have ih' : -PowerSeries.X * PowerSeries.derivative P = P * S := ih lam'
    have hF' : PowerSeries.derivative F = -PowerSeries.C a := by
      rw [hF]
      simp
    have hFa : F * (geom a - 1) = PowerSeries.C a * PowerSeries.X := by
      rw [hF, mul_sub, one_sub_C_mul_geom]
      ring
    have hd : PowerSeries.derivative (P * F)
        = PowerSeries.derivative P * F + P * -PowerSeries.C a := by
      rw [Derivation.leibniz, hF']
      simp only [smul_eq_mul]
      ring
    rw [hd]
    calc -PowerSeries.X * (PowerSeries.derivative P * F + P * -PowerSeries.C a)
        = (-PowerSeries.X * PowerSeries.derivative P) * F
            + PowerSeries.X * P * PowerSeries.C a := by ring
      _ = (P * S) * F + P * (PowerSeries.C a * PowerSeries.X) := by
          rw [ih']
          have hcomm : PowerSeries.X * P * PowerSeries.C a
              = P * (PowerSeries.C a * PowerSeries.X) := by ring
          rw [hcomm]
      _ = P * (S + (geom a - 1)) * F := by
          rw [mul_add, add_mul]
          have hstep : P * (geom a - 1) * F = P * (PowerSeries.C a * PowerSeries.X) := by
            rw [mul_assoc, mul_comm (geom a - 1) F, hFa]
          rw [hstep]
      _ = _ := by ring

section MatrixLayer

variable {n : ℕ}

theorem isUpperTriangular_mul {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsUpperTriangular) (hB : B.IsUpperTriangular) : (A * B).IsUpperTriangular := by
  intro i j hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : k < i
  · rw [hA (i := i) (j := k) hk, zero_mul]
  · rw [hB (i := k) (j := j) (lt_of_lt_of_le hij (le_of_not_gt hk)), mul_zero]

theorem isUpperTriangular_pow {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsUpperTriangular)
    (k : ℕ) : (A ^ k).IsUpperTriangular := by
  induction k with
  | zero =>
    intro i j hij
    change (1 : Matrix (Fin n) (Fin n) ℂ) i j = 0
    have hne : i ≠ j := by
      intro h
      rw [h] at hij
      exact lt_irrefl _ hij
    simp [Matrix.one_apply, hne]
  | succ k ih =>
    rw [pow_succ]
    exact isUpperTriangular_mul ih hA

theorem upperTriangular_pow_diag {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsUpperTriangular)
    (k : ℕ) (i : Fin n) : (A ^ k) i i = (A i i) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    rw [Finset.sum_eq_single i]
    · rw [ih, pow_succ]
    · intro j _ hj
      by_cases hji : j < i
      · rw [isUpperTriangular_pow hA k (i := i) (j := j) hji, zero_mul]
      · rw [hA (i := j) (j := i) (lt_of_le_of_ne (le_of_not_gt hji) hj.symm), mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi

theorem trace_pow_eq_sum_diag_pow {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsUpperTriangular)
    (k : ℕ) : Matrix.trace (A ^ k) = ∑ i, (A i i) ^ k := by
  rw [Matrix.trace]
  exact Finset.sum_congr rfl fun i _ => upperTriangular_pow_diag hA k i

def detOneSub {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : PS :=
  (1 - (PowerSeries.X : PS) • A.map (algebraMap ℂ PS)).det

theorem constantCoeff_detOneSub {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    PowerSeries.constantCoeff (detOneSub A) = 1 := by
  unfold detOneSub
  rw [RingHom.map_det]
  have h : PowerSeries.constantCoeff.mapMatrix
      (1 - (PowerSeries.X : PS) • A.map (algebraMap ℂ PS)) = 1 := by
    ext i j
    simp [Matrix.one_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply]
  rw [h, Matrix.det_one]

theorem detOneSub_eq_prod_diag {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsUpperTriangular) :
    detOneSub A = ∏ i, (1 - PowerSeries.C (A i i) * PowerSeries.X : PS) := by
  unfold detOneSub
  have htri : (1 - (PowerSeries.X : PS) • A.map (algebraMap ℂ PS)).IsUpperTriangular := by
    intro i j hij
    have hne : i ≠ j := by
      intro h
      rw [h] at hij
      exact lt_irrefl _ hij
    rw [Matrix.sub_apply, Matrix.one_apply, if_neg hne]
    rw [Matrix.smul_apply, Matrix.map_apply, hA (i := i) (j := j) hij]
    simp
  rw [Matrix.det_of_isUpperTriangular htri]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Matrix.sub_apply, Matrix.one_apply, if_pos rfl, Matrix.smul_apply, Matrix.map_apply]
  rw [smul_eq_mul]
  rw [show algebraMap ℂ PS (A i i) = PowerSeries.C (A i i) from rfl]
  ring

theorem matrix_log_deriv {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsUpperTriangular) :
    -PowerSeries.X * PowerSeries.derivative (detOneSub A)
      = detOneSub A * PowerSeries.mk (fun m => if m = 0 then 0 else Matrix.trace (A ^ m)) := by
  rw [detOneSub_eq_prod_diag hA]
  have htr : PowerSeries.mk (fun m => if m = 0 then 0 else Matrix.trace (A ^ m))
      = traceSeries (fun i : Fin n => A i i) := by
    ext m
    rw [coeff_traceSeries, PowerSeries.coeff_mk]
    by_cases hm : m = 0
    · simp [hm]
    · simp only [hm, if_false]
      rw [trace_pow_eq_sum_diag_pow hA]
  rw [htr]
  exact eigenvalue_log_deriv n (fun i => A i i)

theorem mk_trace_eq_traceSeries {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ)
    (hA : A.IsUpperTriangular) :
    PowerSeries.mk (fun k => if k = 0 then 0 else Matrix.trace (A ^ k))
      = traceSeries (fun i : Fin m => A i i) := by
  ext n
  rw [coeff_traceSeries, PowerSeries.coeff_mk]
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, if_false]
    rw [trace_pow_eq_sum_diag_pow hA]

end MatrixLayer

end Weil

noncomputable section

open scoped BigOperators
open PowerSeries

namespace Weil

theorem eq_of_logDeriv {f g S : PS} (hS : PowerSeries.constantCoeff S = 0)
    (hf0 : PowerSeries.constantCoeff f = 1) (hg0 : PowerSeries.constantCoeff g = 1)
    (hf : PowerSeries.X * PowerSeries.derivative f = f * S)
    (hg : PowerSeries.X * PowerSeries.derivative g = g * S) : f = g := by
  have hS0 : PowerSeries.coeff 0 S = 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply S, hS]
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | m
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply f,
        PowerSeries.coeff_zero_eq_constantCoeff_apply g, hf0, hg0]
    · have keyf : (m + 1 : ℂ) * PowerSeries.coeff (m + 1) f
          = PowerSeries.coeff (m + 1) (f * S) := by
        have h := congrArg (PowerSeries.coeff (m + 1)) hf
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative] at h
        simpa only [mul_comm] using h
      have keyg : (m + 1 : ℂ) * PowerSeries.coeff (m + 1) g
          = PowerSeries.coeff (m + 1) (g * S) := by
        have h := congrArg (PowerSeries.coeff (m + 1)) hg
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative] at h
        simpa only [mul_comm] using h
      have hcongr : PowerSeries.coeff (m + 1) (f * S) = PowerSeries.coeff (m + 1) (g * S) := by
        rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
        refine Finset.sum_congr rfl fun ⟨a, b⟩ hab => ?_
        have habx : a + b = m + 1 := by simpa [Finset.mem_antidiagonal] using hab
        rcases Nat.eq_or_lt_of_le (by omega : a ≤ m + 1) with ha | ha
        · rw [ha]
          have hb : b = 0 := by omega
          rw [hb, hS0, mul_zero, mul_zero]
        · rw [ih a (by omega)]
      have hmul : (m + 1 : ℂ) * PowerSeries.coeff (m + 1) f
          = (m + 1 : ℂ) * PowerSeries.coeff (m + 1) g := by
        rw [keyf, keyg, hcongr]
      exact mul_left_cancel₀ (by exact_mod_cast Nat.succ_ne_zero m : (m + 1 : ℂ) ≠ 0) hmul

def logZ (N : ℕ → ℂ) : PS := PowerSeries.mk fun k => if k = 0 then 0 else N k / k

theorem constantCoeff_logZ (N : ℕ → ℂ) : PowerSeries.constantCoeff (logZ N) = 0 := by
  simp [logZ, PowerSeries.constantCoeff_mk]

theorem hasSubst_logZ (N : ℕ → ℂ) : PowerSeries.HasSubst (logZ N) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_logZ N)

theorem constantCoeff_subst_of_zero {g f : PS} (hg : PowerSeries.constantCoeff g = 0) :
    PowerSeries.constantCoeff (f.subst g) = PowerSeries.constantCoeff f := by
  have h0 : MvPowerSeries.constantCoeff g = 0 := by
    change PowerSeries.constantCoeff g = 0
    exact hg
  have h := PowerSeries.constantCoeff_subst_of_constantCoeff_zero (R := ℂ) (S := ℂ) h0 f
  exact h

def zetaOf (N : ℕ → ℂ) : PS := (PowerSeries.exp ℂ).subst (logZ N)

theorem derivative_logZ (N : ℕ → ℂ) :
    PowerSeries.derivative (logZ N) = PowerSeries.mk fun k => N (k + 1) := by
  ext k
  rw [PowerSeries.coeff_derivative, logZ, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  rcases k with _ | k
  · simp
  · simp only [Nat.succ_ne_zero, if_false]
    push_cast
    have hX : ((k : ℂ) + 1 + 1) ≠ 0 := by
      have h : ((k + 1 + 1 : ℕ) : ℂ) ≠ 0 := by
        exact_mod_cast (by omega : k + 1 + 1 ≠ 0)
      simpa using h
    rw [div_mul_cancel₀ (N (k + 1 + 1)) hX]

theorem constantCoeff_zetaOf (N : ℕ → ℂ) : PowerSeries.constantCoeff (zetaOf N) = 1 := by
  rw [zetaOf, constantCoeff_subst_of_zero (constantCoeff_logZ N)]
  exact PowerSeries.constantCoeff_exp

theorem zetaOf_log_deriv (N : ℕ → ℂ) :
    PowerSeries.X * PowerSeries.derivative (zetaOf N)
      = zetaOf N * (PowerSeries.X * PowerSeries.mk fun k => N (k + 1)) := by
  rw [zetaOf, PowerSeries.derivative_subst (hasSubst_logZ N), PowerSeries.derivative_exp]
  rw [derivative_logZ]
  ring

theorem exp_add {g h : PS} (hg : PowerSeries.constantCoeff g = 0)
    (hh : PowerSeries.constantCoeff h = 0) :
    (PowerSeries.exp ℂ).subst (g + h)
      = (PowerSeries.exp ℂ).subst g * (PowerSeries.exp ℂ).subst h := by
  have hghcc : PowerSeries.constantCoeff (g + h) = 0 := by simp [hg, hh]
  have hgh : PowerSeries.HasSubst (g + h) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' hghcc
  set S : PS := PowerSeries.X * PowerSeries.derivative (g + h) with hS
  have hS0 : PowerSeries.constantCoeff S = 0 := by
    rw [hS, map_mul, PowerSeries.constantCoeff_X, zero_mul]
  have hf0 : PowerSeries.constantCoeff ((PowerSeries.exp ℂ).subst (g + h)) = 1 := by
    rw [constantCoeff_subst_of_zero hghcc, PowerSeries.constantCoeff_exp]
  have hg0 : PowerSeries.constantCoeff
      ((PowerSeries.exp ℂ).subst g * (PowerSeries.exp ℂ).subst h) = 1 := by
    rw [map_mul, constantCoeff_subst_of_zero hg, constantCoeff_subst_of_zero hh,
      PowerSeries.constantCoeff_exp, one_mul]
  have hf : PowerSeries.X * PowerSeries.derivative ((PowerSeries.exp ℂ).subst (g + h))
      = (PowerSeries.exp ℂ).subst (g + h) * S := by
    rw [PowerSeries.derivative_subst hgh]
    rw [show PowerSeries.derivative (PowerSeries.exp ℂ) = PowerSeries.exp ℂ
      from PowerSeries.derivative_exp ℂ]
    rw [hS]
    ring
  have hg' : PowerSeries.X * PowerSeries.derivative
      ((PowerSeries.exp ℂ).subst g * (PowerSeries.exp ℂ).subst h)
      = ((PowerSeries.exp ℂ).subst g * (PowerSeries.exp ℂ).subst h) * S := by
    rw [Derivation.leibniz]
    have hd1 : PowerSeries.derivative ((PowerSeries.exp ℂ).subst g)
        = (PowerSeries.exp ℂ).subst g * PowerSeries.derivative g := by
      rw [PowerSeries.derivative_subst (PowerSeries.HasSubst.of_constantCoeff_zero' hg),
        PowerSeries.derivative_exp]
    have hd2 : PowerSeries.derivative ((PowerSeries.exp ℂ).subst h)
        = (PowerSeries.exp ℂ).subst h * PowerSeries.derivative h := by
      rw [PowerSeries.derivative_subst (PowerSeries.HasSubst.of_constantCoeff_zero' hh),
        PowerSeries.derivative_exp]
    rw [hd1, hd2]
    have hdh : PowerSeries.derivative (g + h)
        = PowerSeries.derivative g + PowerSeries.derivative h := map_add _ _ _
    rw [hS, hdh]
    simp only [smul_eq_mul]
    ring
  exact eq_of_logDeriv hS0 hf0 hg0 hf hg'

theorem hasSubst_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (g : ι → PS)
    (hg : ∀ i ∈ s, PowerSeries.HasSubst (g i)) :
    PowerSeries.HasSubst (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

theorem exp_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (g : ι → PS)
    (hg : ∀ i ∈ s, PowerSeries.constantCoeff (g i) = 0) :
    (PowerSeries.exp ℂ).subst (∑ i ∈ s, g i) = ∏ i ∈ s, (PowerSeries.exp ℂ).subst (g i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.prod_empty]
    rw [PowerSeries.subst_zero_eq_C_constantCoeff, PowerSeries.constantCoeff_exp]
    simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ha0 : PowerSeries.constantCoeff (g a) = 0 := hg a (Finset.mem_insert_self a t)
    have ht0 : PowerSeries.constantCoeff (∑ i ∈ t, g i) = 0 := by
      rw [map_sum]
      exact Finset.sum_eq_zero fun i hi => hg i (Finset.mem_insert_of_mem hi)
    rw [exp_add ha0 ht0]
    rw [ih fun i hi => hg i (Finset.mem_insert_of_mem hi)]

def logDetInv {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) : PS :=
  PowerSeries.mk fun k => if k = 0 then 0 else Matrix.trace (A ^ k) / k

theorem constantCoeff_logDetInv {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    PowerSeries.constantCoeff (logDetInv A) = 0 := by
  simp [logDetInv, PowerSeries.constantCoeff_mk]

theorem hasSubst_logDetInv {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    PowerSeries.HasSubst (logDetInv A) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_logDetInv A)

theorem derivative_logDetInv {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    PowerSeries.derivative (logDetInv A) = PowerSeries.mk fun k => Matrix.trace (A ^ (k + 1)) := by
  ext k
  rw [PowerSeries.coeff_derivative, logDetInv, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  rcases k with _ | k
  · simp
  · simp only [Nat.succ_ne_zero, if_false]
    push_cast
    have hX : ((k : ℂ) + 1 + 1) ≠ 0 := by
      have h : ((k + 1 + 1 : ℕ) : ℂ) ≠ 0 := by
        exact_mod_cast (by omega : k + 1 + 1 ≠ 0)
      simpa using h
    rw [div_mul_cancel₀ (Matrix.trace (A ^ (k + 1 + 1))) hX]

def invOne (f : PS) : PS := f.invOfUnit 1

theorem mul_invOne {f : PS} (h : PowerSeries.constantCoeff f = 1) : f * invOne f = 1 := by
  rw [invOne, PowerSeries.mul_invOfUnit]
  rw [h]
  rfl

theorem constantCoeff_invOne {f : PS} (h : PowerSeries.constantCoeff f = 1) :
    PowerSeries.constantCoeff (invOne f) = 1 := by
  rw [invOne, PowerSeries.constantCoeff_invOfUnit]
  rfl

theorem X_derivative_logDetInv {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ)
    (hA : A.IsUpperTriangular) :
    PowerSeries.X * PowerSeries.derivative (logDetInv A)
      = traceSeries (fun i : Fin m => A i i) := by
  ext n
  rw [coeff_traceSeries]
  rcases n with _ | n
  · rw [PowerSeries.coeff_zero_X_mul, if_pos rfl]
  · rw [if_neg (Nat.succ_ne_zero n), PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_derivative, logDetInv, PowerSeries.coeff_mk]
    simp only [Nat.succ_ne_zero, if_false]
    push_cast
    field_simp
    rw [trace_pow_eq_sum_diag_pow hA]

theorem invOne_logDeriv {φ T : PS} (hφ : PowerSeries.constantCoeff φ = 1)
    (h : PowerSeries.X * PowerSeries.derivative φ = φ * T) :
    PowerSeries.X * PowerSeries.derivative (invOne φ) = -(invOne φ * T) := by
  set g : PS := invOne φ with hg
  have hdetg : φ * g = 1 := mul_invOne hφ
  have h1 : PowerSeries.derivative φ * g + φ * PowerSeries.derivative g = 0 := by
    have h' := congrArg PowerSeries.derivative hdetg
    rw [Derivation.leibniz, PowerSeries.derivative_one] at h'
    simp only [smul_eq_mul] at h'
    linear_combination h'
  have h2 : PowerSeries.X * (PowerSeries.derivative φ * g + φ * PowerSeries.derivative g) = 0 := by
    rw [h1, mul_zero]
  have h3 : PowerSeries.X * (PowerSeries.derivative φ * g + φ * PowerSeries.derivative g)
      = (PowerSeries.X * PowerSeries.derivative φ) * g
        + φ * (PowerSeries.X * PowerSeries.derivative g) := by ring
  rw [h3, h] at h2
  have h4 : φ * T * g = T := by
    rw [mul_assoc, mul_comm T g, ← mul_assoc, hdetg, one_mul]
  rw [h4] at h2
  have h5 : φ * (PowerSeries.X * PowerSeries.derivative g) = -T := by
    linear_combination h2
  have h6 := congrArg (fun z => g * z) h5
  rw [← mul_assoc, mul_comm g φ, hdetg, one_mul] at h6
  rw [h6]
  ring

theorem exp_logDetInv_eq_invDet {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ)
    (hA : A.IsUpperTriangular) :
    (PowerSeries.exp ℂ).subst (logDetInv A) = invOne (detOneSub A) := by
  set f := (PowerSeries.exp ℂ).subst (logDetInv A) with hf
  set g := invOne (detOneSub A) with hg
  set T : PS := traceSeries (fun i : Fin m => A i i) with hT
  have hf0 : PowerSeries.constantCoeff f = 1 := by
    rw [hf, constantCoeff_subst_of_zero (constantCoeff_logDetInv A)]
    exact PowerSeries.constantCoeff_exp
  have hg0 : PowerSeries.constantCoeff g = 1 := by
    rw [hg]
    exact constantCoeff_invOne (constantCoeff_detOneSub A)
  have hT0 : PowerSeries.constantCoeff T = 0 := by
    rw [hT]
    exact constantCoeff_traceSeries _
  have hfS : PowerSeries.X * PowerSeries.derivative f = f * T := by
    rw [hf, PowerSeries.derivative_subst (hasSubst_logDetInv A), PowerSeries.derivative_exp]
    rw [← mul_assoc, mul_comm (PowerSeries.X) ((PowerSeries.exp ℂ).subst (logDetInv A)),
      mul_assoc, X_derivative_logDetInv A hA, ← hT]
  have hgS : PowerSeries.X * PowerSeries.derivative g = g * T := by
    have hml' : PowerSeries.X * PowerSeries.derivative (detOneSub A)
        = detOneSub A * (-T) := by
      have h := matrix_log_deriv hA
      rw [mk_trace_eq_traceSeries A hA, ← hT] at h
      linear_combination -h
    have hinv := invOne_logDeriv (constantCoeff_detOneSub A) hml'
    rw [hg, hinv]
    ring
  exact eq_of_logDeriv hT0 hf0 hg0 hfS hgS

theorem constantCoeff_exp_subst {g : PS} (hg : PowerSeries.constantCoeff g = 0) :
    PowerSeries.constantCoeff ((PowerSeries.exp ℂ).subst g) = 1 := by
  rw [constantCoeff_subst_of_zero hg, PowerSeries.constantCoeff_exp]

theorem eq_invOne_of_mul_eq_one {a b : PS} (ha : PowerSeries.constantCoeff a = 1)
    (h : a * b = 1) : b = invOne a := by
  have hia : invOne a * a = 1 := by rw [mul_comm]; exact mul_invOne ha
  calc b = 1 * b := (one_mul b).symm
    _ = (invOne a * a) * b := by rw [hia]
    _ = invOne a * (a * b) := by rw [mul_assoc]
    _ = invOne a * 1 := by rw [h]
    _ = invOne a := mul_one _

theorem exp_subst_neg {g : PS} (hg : PowerSeries.constantCoeff g = 0) :
    (PowerSeries.exp ℂ).subst (-g) = invOne ((PowerSeries.exp ℂ).subst g) := by
  have hneg : PowerSeries.constantCoeff (-g) = 0 := by rw [map_neg, hg, neg_zero]
  have hadd := exp_add hg hneg
  have hzero : g + -g = 0 := by abel
  rw [hzero] at hadd
  have h1 : (PowerSeries.exp ℂ).subst (0 : PS) = 1 := by
    rw [PowerSeries.subst_zero_eq_C_constantCoeff, PowerSeries.constantCoeff_exp]
    simp
  rw [h1] at hadd
  exact eq_invOne_of_mul_eq_one (constantCoeff_exp_subst hg) hadd.symm

theorem invOne_invOne {f : PS} (h : PowerSeries.constantCoeff f = 1) :
    invOne (invOne f) = f := by
  have h1 : invOne f * f = 1 := by rw [mul_comm]; exact mul_invOne h
  exact (eq_invOne_of_mul_eq_one (constantCoeff_invOne h) h1).symm

structure GradedFrobenius where
  
  r : ℕ
  
  dim : Fin r → ℕ
  
  mat : (i : Fin r) → Matrix (Fin (dim i)) (Fin (dim i)) ℂ
  
  upper : ∀ i, (mat i).IsUpperTriangular

namespace GradedFrobenius

variable (G : GradedFrobenius)

def pointCount (n : ℕ) : ℂ :=
  ∑ i : Fin G.r, (-1 : ℂ) ^ (i : ℕ) * Matrix.trace ((G.mat i) ^ n)

def signedLog : PS :=
  ∑ i : Fin G.r, if Even (i : ℕ) then logDetInv (G.mat i) else -logDetInv (G.mat i)

def ZProduct : PS :=
  ∏ i : Fin G.r, if Even (i : ℕ) then invOne (detOneSub (G.mat i))
    else detOneSub (G.mat i)

theorem constantCoeff_signedLog : PowerSeries.constantCoeff G.signedLog = 0 := by
  unfold signedLog
  rw [map_sum]
  exact Finset.sum_eq_zero fun i _ => by
    by_cases h : Even (i : ℕ)
    · simp [h, constantCoeff_logDetInv]
    · simp [h, constantCoeff_logDetInv]

theorem logZ_pointCount : logZ G.pointCount = G.signedLog := by
  ext k
  by_cases hk : k = 0
  · subst hk
    rw [logZ, PowerSeries.coeff_mk, if_pos rfl]
    
    unfold signedLog
    rw [map_sum (PowerSeries.coeff 0)]
    exact (Finset.sum_eq_zero fun i _ => by
      by_cases h : Even (i : ℕ)
      · simp [h, constantCoeff_logDetInv]
      · simp [h, constantCoeff_logDetInv]).symm
  · rw [logZ, PowerSeries.coeff_mk, if_neg hk]
    unfold signedLog pointCount
    rw [map_sum (PowerSeries.coeff k)]
    rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : Even (i : ℕ)
    · rw [if_pos h]
      simp only [logDetInv, PowerSeries.coeff_mk, hk, if_false]
      rw [Even.neg_one_pow h, one_mul]
      ring
    · rw [if_neg h]
      have ho : Odd (i : ℕ) := Nat.not_even_iff_odd.mp h
      simp only [map_neg, logDetInv, PowerSeries.coeff_mk, hk, if_false]
      rw [Odd.neg_one_pow ho, neg_mul, one_mul]
      ring

theorem zetaOf_pointCount_eq_ZProduct :
    zetaOf G.pointCount = G.ZProduct := by
  rw [zetaOf, logZ_pointCount]
  rw [show G.signedLog
      = ∑ i : Fin G.r, (if Even (i : ℕ) then logDetInv (G.mat i) else -logDetInv (G.mat i))
      from rfl]
  rw [exp_sum]
  · unfold ZProduct
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases h : Even (i : ℕ)
    · rw [if_pos h, if_pos h]
      exact exp_logDetInv_eq_invDet (G.mat i) (G.upper i)
    · rw [if_neg h, if_neg h]
      
      have hL : PowerSeries.constantCoeff (logDetInv (G.mat i)) = 0 :=
        constantCoeff_logDetInv _
      rw [exp_subst_neg hL]
      rw [exp_logDetInv_eq_invDet (G.mat i) (G.upper i)]
      exact invOne_invOne (constantCoeff_detOneSub _)
  · intro i _
    by_cases h : Even (i : ℕ)
    · simp [h, constantCoeff_logDetInv]
    · simp [h, constantCoeff_logDetInv]

end GradedFrobenius

theorem multiset_prod_X_sub_C_coeff_bound (s : Multiset ℂ) {M : ℝ} (hM : 0 ≤ M) :
    ∀ (h : ∀ a ∈ s, ‖a‖ ≤ M) (k : ℕ),
      ‖(s.map (fun a => (Polynomial.X - Polynomial.C a : Polynomial ℂ))).prod.coeff k‖ ≤ (1 + M) ^ s.card := by
  intro h k
  revert h k
  induction s using Multiset.induction with
  | empty =>
    intro h k
    rw [Multiset.map_zero, Multiset.prod_zero]
    rw [Polynomial.coeff_one]
    by_cases hk : k = 0
    · simp [hk]
    · simp [hk]
  | cons a s ih =>
    intro h k
    have ha : ‖a‖ ≤ M := h a (Multiset.mem_cons_self a s)
    have hs : ∀ b ∈ s, ‖b‖ ≤ M := fun b hb => h b (Multiset.mem_cons_of_mem hb)
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    cases k with
    | zero =>
      have hcoeff : ((Polynomial.X - Polynomial.C a : Polynomial ℂ) * (s.map (fun a => Polynomial.X - Polynomial.C a)).prod).coeff 0
          = -a * ((s.map (fun a => Polynomial.X - Polynomial.C a)).prod).coeff 0 := by
        rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul_zero, Polynomial.coeff_C_mul]
        ring
      rw [hcoeff]
      calc ‖-a * ((s.map (fun a => Polynomial.X - Polynomial.C a)).prod).coeff 0‖
          = ‖a‖ * ‖((s.map (fun a => Polynomial.X - Polynomial.C a)).prod).coeff 0‖ := by
            rw [norm_mul, norm_neg]
        _ ≤ M * (1 + M) ^ s.card :=
            mul_le_mul ha (ih hs 0) (norm_nonneg _) hM
        _ ≤ (1 + M) * (1 + M) ^ s.card :=
            mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (by linarith) _)
        _ = (1 + M) ^ (s.card + 1) := by rw [pow_succ']
    | succ k =>
      have hcoeff : ((Polynomial.X - Polynomial.C a : Polynomial ℂ) * (s.map (fun a => Polynomial.X - Polynomial.C a)).prod).coeff (k + 1)
          = ((s.map (fun a => Polynomial.X - Polynomial.C a)).prod).coeff k
            - a * ((s.map (fun a => Polynomial.X - Polynomial.C a)).prod).coeff (k + 1) := by
        rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
      rw [hcoeff]
      calc ‖((s.map (fun a => Polynomial.X - Polynomial.C a)).prod).coeff k
            - a * ((s.map (fun a => Polynomial.X - Polynomial.C a)).prod).coeff (k + 1)‖
          ≤ ‖((s.map (fun a => Polynomial.X - Polynomial.C a)).prod).coeff k‖
            + ‖a * ((s.map (fun a => Polynomial.X - Polynomial.C a)).prod).coeff (k + 1)‖ := norm_sub_le _ _
        _ ≤ (1 + M) ^ s.card + M * (1 + M) ^ s.card := by
            gcongr
            · exact ih hs k
            · rw [norm_mul]
              exact mul_le_mul ha (ih hs (k + 1)) (norm_nonneg _) hM
        _ = (1 + M) ^ (s.card + 1) := by ring

theorem coeff_bound_of_splits_monic {f : Polynomial ℂ} (hf : f.Splits) (hm : f.Monic)
    {M : ℝ} (hM : 0 ≤ M) (hroot : ∀ a ∈ f.roots, ‖a‖ ≤ M) (k : ℕ) :
    ‖f.coeff k‖ ≤ (1 + M) ^ f.natDegree := by
  conv_lhs => rw [hf.eq_prod_roots_of_monic hm]
  have hcard : f.natDegree = f.roots.card := by
    rw [hf.eq_prod_roots_of_monic hm,
      Polynomial.natDegree_multiset_prod_of_monic
        (t := f.roots.map (fun a => (Polynomial.X - Polynomial.C a : Polynomial ℂ))) (by
          intro g hg
          obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hg
          exact Polynomial.monic_X_sub_C a)]
    simp
  rw [hcard]
  exact multiset_prod_X_sub_C_coeff_bound f.roots hM hroot k

def IsWeilPure (q : ℝ) (i : ℕ) (alpha : ℂ) : Prop := ‖alpha‖ ^ 2 = q ^ i

structure WeilICohomologyData where
  
  q : ℝ
  hq : 1 < q
  
  dim : ℕ → ℕ
  
  charpolyOf : ℕ → ℕ → Polynomial ℂ
  monic : ∀ l i, (charpolyOf l i).Monic
  
  splits : ∀ l i, (charpolyOf l i).Splits
  
  pure : ∀ (l i : ℕ) (a : ℂ), a ∈ (charpolyOf l i).roots → ‖a‖ ^ 2 = q ^ i
  
  integral : ∀ l i, ∃ P : Polynomial ℤ, P.map (Int.castRingHom ℂ) = charpolyOf l i
  
  dim_eq : ∀ l i, (charpolyOf l i).natDegree = dim i

namespace WeilICohomologyData

variable (D : WeilICohomologyData)

theorem charpoly_coeff_bound (l i k : ℕ) :
    ‖(D.charpolyOf l i).coeff k‖ ≤ (1 + D.q ^ ((i : ℝ) / 2)) ^ D.dim i := by
  have hq0 : (0 : ℝ) < D.q := zero_lt_one.trans D.hq
  have hM : (0 : ℝ) ≤ D.q ^ ((i : ℝ) / 2) := Real.rpow_nonneg hq0.le _
  have hroot : ∀ a ∈ (D.charpolyOf l i).roots, ‖a‖ ≤ D.q ^ ((i : ℝ) / 2) := by
    intro a ha
    have h2 : ‖a‖ ^ 2 = D.q ^ i := D.pure l i a ha
    have hh : (0 : ℝ) ≤ ‖a‖ := norm_nonneg _
    have hsqrt : ‖a‖ = D.q ^ (((i : ℕ) : ℝ) / 2) := by
      rw [← Real.sqrt_sq hh, h2, Real.sqrt_eq_rpow, ← Real.rpow_natCast D.q i,
        ← Real.rpow_mul hq0.le]
      congr 1
      ring
    exact le_of_eq hsqrt
  have h := coeff_bound_of_splits_monic (D.splits l i) (D.monic l i) hM hroot k
  rw [D.dim_eq l i] at h
  exact h

end WeilICohomologyData

theorem integer_coeff_bound (D : WeilICohomologyData) (l i k : ℕ) {P : Polynomial ℤ}
    (hP : P.map (Int.castRingHom ℂ) = D.charpolyOf l i) :
    ‖((P.coeff k : ℤ) : ℂ)‖ ≤ (1 + D.q ^ ((i : ℝ) / 2)) ^ D.dim i := by
  have hcoeff : (D.charpolyOf l i).coeff k = ((P.coeff k : ℤ) : ℂ) := by
    rw [← hP, Polynomial.coeff_map]
    rfl
  rw [← hcoeff]
  exact D.charpoly_coeff_bound l i k

theorem exists_finset_int_vectors (B : ℝ) (d : ℕ) :
    ∃ S : Finset (Fin (d + 1) → ℤ),
      ∀ v : Fin (d + 1) → ℤ, (∀ k, |(v k : ℝ)| ≤ B) → v ∈ S := by
  set n : ℤ := ⌈B⌉ with hn
  refine ⟨(Finset.univ : Finset (Fin (d + 1) → {z : ℤ // z ∈ Finset.Icc (-n) n})).image
    (fun f => fun k => (f k).1), ?_⟩
  intro v hv
  rw [Finset.mem_image]
  refine ⟨fun k => ⟨v k, ?_⟩, Finset.mem_univ _, ?_⟩
  · rw [Finset.mem_Icc]
    constructor
    · have h1 : -B ≤ (v k : ℝ) := (abs_le.mp (hv k)).1
      have h2 : (-(n : ℝ)) ≤ -B := by
        have := Int.le_ceil B
        linarith
      exact_mod_cast le_trans h2 h1
    · have h1 : (v k : ℝ) ≤ B := (abs_le.mp (hv k)).2
      have h2 : B ≤ (n : ℝ) := Int.le_ceil B
      exact_mod_cast le_trans h1 h2
  · funext k
    rfl

theorem finite_int_charpoly_coeff_vectors (D : WeilICohomologyData) (l i : ℕ)
    {P : Polynomial ℤ} (hP : P.map (Int.castRingHom ℂ) = D.charpolyOf l i) :
    ∃ S : Finset (Fin (D.dim i + 1) → ℤ),
      (fun k : Fin (D.dim i + 1) => P.coeff (k : ℕ)) ∈ S := by
  obtain ⟨S, hS⟩ := exists_finset_int_vectors
    ((1 + D.q ^ ((i : ℝ) / 2)) ^ D.dim i) (D.dim i)
  refine ⟨S, hS (fun k : Fin (D.dim i + 1) => P.coeff (k : ℕ)) ?_⟩
  intro k
  have h := integer_coeff_bound D l i (k : ℕ) hP
  rw [Complex.norm_intCast] at h
  exact h

def intModel (D : WeilICohomologyData) (l i : ℕ) : Polynomial ℤ :=
  Classical.choose (D.integral l i)

theorem intModel_spec (D : WeilICohomologyData) (l i : ℕ) :
    (intModel D l i).map (Int.castRingHom ℂ) = D.charpolyOf l i :=
  Classical.choose_spec (D.integral l i)

theorem finite_range_int_coeff_vectors (D : WeilICohomologyData) (i : ℕ) :
    Set.Finite (Set.range (fun l : ℕ =>
      (fun k : Fin (D.dim i + 1) => (intModel D l i).coeff (k : ℕ)))) := by
  have hq0 : (0 : ℝ) < D.q := zero_lt_one.trans D.hq
  obtain ⟨S, hS⟩ := exists_finset_int_vectors
    ((1 + D.q ^ ((i : ℝ) / 2)) ^ D.dim i) (D.dim i)
  refine Set.Finite.subset (S.finite_toSet) ?_
  rintro v ⟨l, rfl⟩
  refine hS _ ?_
  intro k
  have h := integer_coeff_bound D l i (k : ℕ) (intModel_spec D l i)
  rw [Complex.norm_intCast] at h
  exact h

def polyOfVec (d : ℕ) (v : Fin (d + 1) → ℤ) : Polynomial ℤ :=
  ∑ k : Fin (d + 1), Polynomial.C (v k) * Polynomial.X ^ (k : ℕ)

theorem polyOfVec_coeff {d : ℕ} (v : Fin (d + 1) → ℤ) {k : ℕ} (hk : k ≤ d) :
    (polyOfVec d v).coeff k = v ⟨k, Nat.lt_succ_of_le hk⟩ := by
  rw [polyOfVec, Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single ⟨k, Nat.lt_succ_of_le hk⟩]
  · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    simp
  · intro b _ hb
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    have hne : k ≠ (b : ℕ) := by
      intro h; exact hb (Fin.ext h.symm)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem polyOfVec_eq_of_natDegree_le {d : ℕ} {p : Polynomial ℤ} (hp : p.natDegree ≤ d) :
    p = polyOfVec d (fun k => p.coeff (k : ℕ)) := by
  ext k
  by_cases hk : k ≤ d
  · rw [polyOfVec_coeff _ hk]
  · push_neg at hk
    have h1 : p.coeff k = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp hk)
    have h2 : (polyOfVec d (fun k => p.coeff (k : ℕ))).coeff k = 0 := by
      rw [polyOfVec, Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      have hne : k ≠ (j : ℕ) := by
        intro h; have : (j : ℕ) ≤ d := Nat.le_of_lt_succ j.isLt; omega
      simp [hne]
    rw [h1, h2]

theorem natDegree_intModel (D : WeilICohomologyData) (l i : ℕ) :
    (intModel D l i).natDegree = D.dim i := by
  have hinj : Function.Injective (Int.castRingHom ℂ) := fun a b h => by
    simpa using congrArg Complex.re h
  rw [← Polynomial.natDegree_map_eq_of_injective hinj]
  rw [intModel_spec, D.dim_eq]

theorem finite_range_int_model (D : WeilICohomologyData) (i : ℕ) :
    Set.Finite (Set.range (fun l : ℕ => intModel D l i)) := by
  obtain ⟨S, hS⟩ := exists_finset_int_vectors
    ((1 + D.q ^ ((i : ℝ) / 2)) ^ D.dim i) (D.dim i)
  have hsub : Set.range (fun l : ℕ => intModel D l i) ⊆
      (fun v : Fin (D.dim i + 1) → ℤ => polyOfVec (D.dim i) v) '' (S : Set _) := by
    rintro p ⟨l, rfl⟩
    have hv : (fun k : Fin (D.dim i + 1) => (intModel D l i).coeff (k : ℕ)) ∈ S := by
      refine hS _ ?_
      intro k
      have h := integer_coeff_bound D l i (k : ℕ) (intModel_spec D l i)
      rw [Complex.norm_intCast] at h
      exact h
    refine ⟨_, hv, ?_⟩
    symm
    apply polyOfVec_eq_of_natDegree_le
    rw [natDegree_intModel]
  exact Set.Finite.subset (Set.Finite.image _ S.finite_toSet) hsub

def WeilConjectureI (D : WeilICohomologyData) : Prop :=
  ∃ P : ℕ → Polynomial ℤ, ∀ l i,
    (P i).map (Int.castRingHom ℂ) = D.charpolyOf l i

def WeilConjectureII (D : WeilICohomologyData) : Prop :=
  ∀ (l i : ℕ) (a : ℂ), a ∈ (D.charpolyOf l i).roots → IsWeilPure D.q i a

end Weil

noncomputable section

open scoped BigOperators
open PowerSeries Polynomial
open Matrix

namespace Weil

def tateEigen (q : ℂ) (r : ℤ) : ℂ := q ^ (-r)

def PureWeight (q : ℂ) (w : ℤ) (alpha : ℂ) : Prop := ‖alpha‖ = ‖q‖ ^ ((w : ℝ) / 2)

theorem pureWeight_zero (q : ℂ) : PureWeight q 0 1 := by
  simp [PureWeight]

theorem pureWeight_one (q : ℂ) : PureWeight q 0 (1 : ℂ) := pureWeight_zero q

theorem charpoly_smul_inv_eq {n : ℕ} (A J : Matrix (Fin n) (Fin n) ℂ) (c : ℂ)
    (hJ : IsUnit J.det) (hA : IsUnit A.det)
    (hpair : Matrix.transpose A * J * A = c • J) :
    (c • A⁻¹).charpoly = A.charpoly := by
  have hAi : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA
  have hJi : J * J⁻¹ = 1 := Matrix.mul_nonsing_inv J hJ
  have hJim : J⁻¹ * J = 1 := Matrix.nonsing_inv_mul J hJ
  have h2 : Matrix.transpose A * J = c • (J * A⁻¹) := by
    have h := congrArg (fun M => M * A⁻¹) hpair
    rw [Matrix.mul_assoc, hAi, Matrix.mul_one, Matrix.smul_mul] at h
    exact h
  have h5 : J⁻¹ * Matrix.transpose A * J = c • A⁻¹ := by
    calc J⁻¹ * Matrix.transpose A * J = J⁻¹ * (Matrix.transpose A * J) := by
          rw [Matrix.mul_assoc]
      _ = J⁻¹ * (c • (J * A⁻¹)) := by rw [h2]
      _ = c • (J⁻¹ * (J * A⁻¹)) := by rw [Matrix.mul_smul]
      _ = c • A⁻¹ := by rw [← Matrix.mul_assoc, hJim, Matrix.one_mul]
  have h6 : (J⁻¹ * Matrix.transpose A * J).charpoly = A.charpoly := by
    rw [Matrix.mul_assoc]
    rw [Matrix.charpoly_mul_comm]
    have hm : (Matrix.transpose A * J) * J⁻¹ = Matrix.transpose A := by
      rw [Matrix.mul_assoc, hJi, Matrix.mul_one]
    rw [hm, Matrix.charpoly_transpose]
  rw [h5] at h6
  exact h6

theorem eigenvalue_reciprocity {n : ℕ} (A J : Matrix (Fin n) (Fin n) ℂ) (c : ℂ)
    (hc : c ≠ 0) (hJ : IsUnit J.det) (hA : IsUnit A.det)
    (hpair : Matrix.transpose A * J * A = c • J) {α : ℂ}
    (hα : A.charpoly.IsRoot α) (hα0 : α ≠ 0) :
    A.charpoly.IsRoot (c / α) := by
  have hchar : (c • A⁻¹).charpoly = A.charpoly :=
    charpoly_smul_inv_eq A J c hJ hA hpair
  rw [← hchar, Polynomial.IsRoot, Matrix.eval_charpoly]
  have hαdet : (Matrix.scalar (Fin n) α - A).det = 0 := by
    have := hα
    rw [Polynomial.IsRoot, Matrix.eval_charpoly] at this
    exact this
  have hscα : α • (1 : Matrix (Fin n) (Fin n) ℂ) = Matrix.scalar (Fin n) α := by
    ext i j
    simp [Matrix.scalar_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply]
  have hsc : (c / α) • (1 : Matrix (Fin n) (Fin n) ℂ) = Matrix.scalar (Fin n) (c / α) := by
    ext i j
    simp [Matrix.scalar_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply]
  have hfac : (c / α) • (1 - α • A⁻¹) = Matrix.scalar (Fin n) (c / α) - c • A⁻¹ := by
    rw [smul_sub, smul_smul, hsc]
    congr 1
    field_simp
  rw [← hfac, Matrix.det_smul]
  have hzero : (1 - α • A⁻¹).det = 0 := by
    have hmul : A⁻¹ * (A - α • 1) = 1 - α • A⁻¹ := by
      calc A⁻¹ * (A - α • 1) = A⁻¹ * A - A⁻¹ * (α • 1) := Matrix.mul_sub _ _ _
        _ = 1 - α • (A⁻¹ * 1) := by rw [Matrix.mul_smul, Matrix.nonsing_inv_mul A hA]
        _ = 1 - α • A⁻¹ := by rw [Matrix.mul_one]
    rw [← hmul, Matrix.det_mul]
    have hdet : (A - α • (1 : Matrix (Fin n) (Fin n) ℂ)).det = 0 := by
      have hneg : A - α • 1 = -(α • 1 - A) := by abel
      rw [hneg, hscα, Matrix.det_neg, hαdet, mul_zero]
    rw [hdet, mul_zero]
  rw [hzero, mul_zero]

structure DualityPair where
  
  L : ℕ
  
  q : ℂ
  
  N : ℕ
  hq : q ≠ 0
  
  J : Matrix (Fin L) (Fin L) ℂ
  
  A : Matrix (Fin L) (Fin L) ℂ
  hJ : IsUnit J.det
  hA : IsUnit A.det
  
  hpair : Matrix.transpose A * J * A = (q ^ N) • J

namespace DualityPair

variable (D : DualityPair)

theorem hc : (D.q ^ D.N) ≠ 0 := pow_ne_zero _ D.hq

theorem eigenvalue_reciprocity {α : ℂ} (hα : D.A.charpoly.IsRoot α) (hα0 : α ≠ 0) :
    D.A.charpoly.IsRoot (D.q ^ D.N / α) :=
  Weil.eigenvalue_reciprocity D.A D.J (D.q ^ D.N) D.hc D.hJ D.hA D.hpair hα hα0

theorem charpoly_self_dual :
    (D.q ^ D.N • D.A⁻¹).charpoly = D.A.charpoly :=
  Weil.charpoly_smul_inv_eq D.A D.J (D.q ^ D.N) D.hJ D.hA D.hpair

theorem det_sq : D.A.det * D.A.det = (D.q ^ D.N) ^ D.L := by
  have hAi : D.A * D.A⁻¹ = 1 := Matrix.mul_nonsing_inv D.A D.hA
  have h6 : (D.q ^ D.N • D.A⁻¹).charpoly = D.A.charpoly := D.charpoly_self_dual
  have h0 := congrArg (fun p => Polynomial.coeff p 0) h6
  rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_eq_eval_zero] at h0
  rw [Matrix.eval_charpoly, Matrix.eval_charpoly] at h0
  have hs : (Matrix.scalar (Fin D.L) (0 : ℂ)) = 0 := by
    ext i j
    simp [Matrix.scalar_apply, Matrix.zero_apply]
  rw [hs, zero_sub, zero_sub, Matrix.det_neg, Matrix.det_neg] at h0
  rw [Matrix.det_smul] at h0
  simp only [Fintype.card_fin] at h0
  have hdet : D.A⁻¹.det * D.A.det = 1 := by
    have := congrArg Matrix.det hAi
    rw [Matrix.det_mul, Matrix.det_one, mul_comm] at this
    exact this
  have hc : ((-1 : ℂ) ^ D.L) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h0' : (D.q ^ D.N) ^ D.L * D.A⁻¹.det = D.A.det := mul_left_cancel₀ hc h0
  have hmul := congrArg (fun z => z * D.A.det) h0'
  rw [mul_assoc, hdet, mul_one] at hmul
  rw [← hmul]

end DualityPair

structure PoincareDualityData where
  
  n : ℕ
  
  q : ℂ
  
  c : ℂ
  
  eig : Fin n → ℂ
  hq : q ≠ 0
  hc : c ≠ 0
  heig : ∀ i, eig i ≠ 0

namespace PoincareDualityData

variable (D : PoincareDualityData)

theorem sum_recip (recip : Equiv.Perm (Fin D.n))
    (recip_spec : ∀ i, D.eig (recip i) = D.c / D.eig i) :
    ∑ i, D.eig i = D.c * ∑ i, (D.eig i)⁻¹ := by
  have h : ∑ i, D.eig i = ∑ i, D.c / D.eig i := by
    rw [← Equiv.sum_comp recip (fun i => D.eig i)]
    exact Finset.sum_congr rfl fun i _ => recip_spec i
  rw [h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [div_eq_mul_inv]

theorem prod_sq (recip : Equiv.Perm (Fin D.n))
    (recip_spec : ∀ i, D.eig (recip i) = D.c / D.eig i) :
    (∏ i, D.eig i) * (∏ i, D.eig i) = D.c ^ D.n := by
  have hne : (∏ i, D.eig i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => D.heig i
  have h : ∏ i, D.eig i = ∏ i, D.c / D.eig i := by
    rw [← Equiv.prod_comp recip (fun i => D.eig i)]
    exact Finset.prod_congr rfl fun i _ => recip_spec i
  have h2 : ∏ i, D.c / D.eig i = D.c ^ D.n / ∏ i, D.eig i := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hmain : (∏ i, D.eig i) = D.c ^ D.n / ∏ i, D.eig i := h.trans h2
  have hmul := congrArg (fun z => z * (∏ i, D.eig i)) hmain
  rw [div_mul_cancel₀ _ hne] at hmul
  simpa using hmul

theorem prod_one_sub_recip (recip : Equiv.Perm (Fin D.n))
    (recip_spec : ∀ i, D.eig (recip i) = D.c / D.eig i) (t : ℂ) :
    ∏ i, (1 - D.eig i * t) = ∏ i, (1 - (D.c / D.eig i) * t) := by
  rw [← Equiv.prod_comp recip (fun i => 1 - D.eig i * t)]
  exact Finset.prod_congr rfl fun i _ => by rw [recip_spec i]

theorem prod_charpoly_reversal (recip : Equiv.Perm (Fin D.n))
    (recip_spec : ∀ i, D.eig (recip i) = D.c / D.eig i) (t : ℂ) :
    (∏ i, D.eig i) * ∏ i, (1 - D.eig i * t)
      = (-D.c) ^ D.n * ∏ i, (t - D.eig i / D.c) := by
  have hfac : ∀ i, D.eig i - D.c * t = D.eig i * (1 - (D.c / D.eig i) * t) := by
    intro i
    field_simp [D.heig i]
  have hfac2 : ∀ i, D.eig i - D.c * t = (-D.c) * (t - D.eig i / D.c) := by
    intro i
    field_simp [D.hc]
    ring
  have h1 : ∏ i, (D.eig i - D.c * t)
      = (∏ i, D.eig i) * ∏ i, (1 - (D.c / D.eig i) * t) := by
    rw [show (∏ i, (D.eig i - D.c * t))
        = ∏ i, (D.eig i * (1 - (D.c / D.eig i) * t)) from
      Finset.prod_congr rfl fun i _ => hfac i]
    rw [Finset.prod_mul_distrib]
  have h2 : ∏ i, (D.eig i - D.c * t)
      = (-D.c) ^ D.n * ∏ i, (t - D.eig i / D.c) := by
    rw [show (∏ i, (D.eig i - D.c * t))
        = ∏ i, ((-D.c) * (t - D.eig i / D.c)) from
      Finset.prod_congr rfl fun i _ => hfac2 i]
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [D.prod_one_sub_recip recip recip_spec t, ← h1]
  exact h2

end PoincareDualityData

structure FunctionalEquationData where
  
  n : ℕ
  q : ℂ
  hq : q ≠ 0
  
  chi : ℕ
  
  eps : ℂ
  heps : eps = 1 ∨ eps = -1

namespace FunctionalEquationData

variable (F : FunctionalEquationData)

theorem eps_sq : F.eps * F.eps = 1 := by
  rcases F.heps with h | h <;> rw [h] <;> norm_num

theorem eps_ne_zero : F.eps ≠ 0 := by
  rcases F.heps with h | h <;> rw [h] <;> norm_num

end FunctionalEquationData

structure CurveCohomology where
  
  h1 : ℕ
  
  affine : Bool
  
  eig : Fin h1 → ℂ
  
  h1c : ℕ
  h1c_eq : h1c = h1
  
  h2c : ℕ
  h2c_eq : h2c = 1
  
  h0c : ℕ
  h0c_eq : h0c = if affine then 0 else 0

theorem curve_h0c_eq_zero (C : CurveCohomology) (h : C.affine = true) : C.h0c = 0 := by
  rw [C.h0c_eq]
  simp

theorem curve_h2c_eq_one (C : CurveCohomology) : C.h2c = 1 := C.h2c_eq

theorem curve_h1c_eq (C : CurveCohomology) : C.h1c = C.h1 := C.h1c_eq

end Weil

noncomputable section

open scoped BigOperators
open PowerSeries

namespace Weil

abbrev PR := PowerSeries ℝ

def NonnegCoeffs (f : PR) : Prop := ∀ n, 0 ≤ PowerSeries.coeff n f

theorem NonnegCoeffs.add {f g : PR} (hf : NonnegCoeffs f) (hg : NonnegCoeffs g) :
    NonnegCoeffs (f + g) := by
  intro n
  simpa using add_nonneg (hf n) (hg n)

theorem NonnegCoeffs.mul {f g : PR} (hf : NonnegCoeffs f) (hg : NonnegCoeffs g) :
    NonnegCoeffs (f * g) := by
  intro n
  rw [PowerSeries.coeff_mul]
  exact Finset.sum_nonneg fun p _ => mul_nonneg (hf p.1) (hg p.2)

theorem NonnegCoeffs.zero : NonnegCoeffs 0 := fun n => by simp

theorem NonnegCoeffs.const_mul {f : PR} (hf : NonnegCoeffs f) {c : ℝ} (hc : 0 ≤ c) :
    NonnegCoeffs (PowerSeries.C c * f) := by
  intro n
  rw [PowerSeries.coeff_C_mul]
  exact mul_nonneg hc (hf n)

theorem NonnegCoeffs.sum {ι : Type*} (s : Finset ι) {f : ι → PR}
    (hf : ∀ i ∈ s, NonnegCoeffs (f i)) : NonnegCoeffs (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (NonnegCoeffs.zero : NonnegCoeffs (0 : PR))
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

def geomR (a : ℝ) : PR := PowerSeries.mk fun n => a ^ n

@[simp] theorem coeff_geomR (a : ℝ) (n : ℕ) : PowerSeries.coeff n (geomR a) = a ^ n := by
  rw [geomR, PowerSeries.coeff_mk]

theorem nonnegCoeffs_geom {a : ℝ} (ha : 0 ≤ a) : NonnegCoeffs (geomR a) := by
  intro n
  rw [coeff_geomR]
  exact pow_nonneg ha n

theorem one_sub_C_mul_geomR (a : ℝ) :
    (1 - PowerSeries.C a * PowerSeries.X : PR) * geomR a = 1 := by
  have h1 : (PowerSeries.mk (fun _ => (1 : ℝ)) : PR) * (1 - PowerSeries.X) = 1 :=
    PowerSeries.mk_one_mul_one_sub_eq_one ℝ
  have h2 := congrArg (PowerSeries.rescale a) h1
  rw [map_mul, map_one, map_sub, map_one, PowerSeries.rescale_X] at h2
  rw [show geomR a = PowerSeries.rescale a (PowerSeries.mk fun _ => (1 : ℝ)) from by
    rw [PowerSeries.rescale_mk, geomR]
    congr 1
    funext n
    simp, mul_comm]
  exact h2

theorem summable_of_coeff_le {f g : PR} (hf : NonnegCoeffs f) (hg : NonnegCoeffs g)
    (hle : ∀ n, PowerSeries.coeff n g ≤ PowerSeries.coeff n f) {r : ℝ} (hr : 0 ≤ r)
    (hsum : Summable fun n => PowerSeries.coeff n f * r ^ n) :
    Summable fun n => PowerSeries.coeff n g * r ^ n := by
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hsum
  · exact mul_nonneg (hg n) (pow_nonneg hr n)
  · exact mul_le_mul_of_nonneg_right (hle n) (pow_nonneg hr n)

theorem coeff_le_of_mul {f g h : PR} (hg : NonnegCoeffs g) (hh : NonnegCoeffs h)
    (hh0 : PowerSeries.coeff 0 h = 1) (hmul : f = g * h) :
    ∀ n, PowerSeries.coeff n g ≤ PowerSeries.coeff n f := by
  intro n
  rw [hmul, PowerSeries.coeff_mul]
  
  have hnonneg : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal n,
      0 ≤ PowerSeries.coeff p.1 g * PowerSeries.coeff p.2 h :=
    fun p _ => mul_nonneg (hg p.1) (hh p.2)
  have hmem : (n, 0) ∈ Finset.HasAntidiagonal.antidiagonal n := by
    simp
  have hsingle := Finset.single_le_sum hnonneg hmem
  rwa [hh0, mul_one] at hsingle

theorem summable_of_factor {f g h : PR} (hg : NonnegCoeffs g) (hh : NonnegCoeffs h)
    (hh0 : PowerSeries.coeff 0 h = 1) (hmul : f = g * h) {r : ℝ} (hr : 0 ≤ r)
    (hsum : Summable fun n => PowerSeries.coeff n f * r ^ n) :
    Summable fun n => PowerSeries.coeff n g * r ^ n :=
  summable_of_coeff_le (f := f) (g := g) (hmul.symm ▸ NonnegCoeffs.mul hg hh) hg
    (coeff_le_of_mul (f := f) hg hh hh0 hmul) hr hsum

theorem estimate_upper {q : ℝ} (hq : 1 < q) {beta : ℝ} {alpha : ℂ}
    (h : ∀ k : ℕ, 1 ≤ k → ‖alpha‖ ^ (2 * k) ≤ q ^ (k * beta + 1)) :
    ‖alpha‖ ≤ q ^ (beta / 2) := by
  by_contra hle
  push_neg at hle
  have hq1 : 0 < q := lt_trans zero_lt_one hq
  set x : ℝ := ‖alpha‖ / q ^ (beta / 2) with hx
  have hqpos : 0 < q ^ (beta / 2) := Real.rpow_pos_of_pos hq1 _
  have hx1 : 1 < x := by
    rw [hx, one_lt_div hqpos]
    exact hle
  have hx2 : 1 < x ^ 2 := by nlinarith
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt q hx2
  have hm1 : 1 ≤ m := by
    by_contra h0
    push_neg at h0
    interval_cases m
    · simp at hm
      linarith
  have hmb := h m hm1
  
  have hal : ‖alpha‖ = x * q ^ (beta / 2) := by
    rw [hx]
    field_simp
  
  have hqpow : (q ^ (beta / 2)) ^ (2 * m) = q ^ ((m : ℝ) * beta) := by
    rw [← Real.rpow_natCast (q ^ (beta / 2)) (2 * m),
      ← Real.rpow_mul (le_of_lt hq1)]
    congr 1
    push_cast
    ring
  rw [hal, mul_pow, hqpow] at hmb
  
  have hqsplit : q ^ ((m : ℝ) * beta + 1) = q ^ ((m : ℝ) * beta) * q := by
    rw [Real.rpow_add hq1]
    norm_num
  rw [hqsplit] at hmb
  
  have hQpos : 0 < q ^ ((m : ℝ) * beta) := Real.rpow_pos_of_pos hq1 _
  rw [mul_comm (q ^ ((m : ℝ) * beta)) q] at hmb
  have hxm : x ^ (2 * m) ≤ q := le_of_mul_le_mul_right hmb hQpos
  rw [pow_mul] at hxm
  linarith

theorem estimate_lower {q : ℝ} (hq : 1 < q) {beta : ℝ} {alpha : ℂ}
    (hne : alpha ≠ 0) (hdual : q ^ beta / ‖alpha‖ ≤ q ^ (beta / 2)) :
    q ^ (beta / 2) ≤ ‖alpha‖ := by
  have hq1 : 0 < q := lt_trans zero_lt_one hq
  have hqpos : 0 < q ^ (beta / 2) := Real.rpow_pos_of_pos hq1 _
  have hqa : 0 < ‖alpha‖ := norm_pos_iff.mpr hne
  have hsplit : q ^ beta = q ^ (beta / 2) * q ^ (beta / 2) := by
    rw [← Real.rpow_add hq1]
    ring_nf
  rw [hsplit, div_le_iff₀ hqa] at hdual
  rw [mul_comm (q ^ (beta / 2)) ‖alpha‖] at hdual
  exact le_of_mul_le_mul_right hdual hqpos

theorem fundamental_estimate_eq {r : ℕ} {q : ℝ} (hq : 1 < q) {beta : ℝ}
    (eig : Fin r → ℂ) (hne : ∀ i, eig i ≠ 0)
    (hbound : ∀ (k : ℕ), 1 ≤ k → ∀ i, ‖eig i‖ ^ (2 * k) ≤ q ^ (k * beta + 1))
    (hdual : ∀ i, ∃ j, ‖eig j‖ = q ^ beta / ‖eig i‖) :
    ∀ i, ‖eig i‖ = q ^ (beta / 2) := by
  intro i
  refine le_antisymm (estimate_upper hq (fun k hk => hbound k hk i)) ?_
  obtain ⟨j, hj⟩ := hdual i
  have hupj : ‖eig j‖ ≤ q ^ (beta / 2) := estimate_upper hq (fun k hk => hbound k hk j)
  rw [hj] at hupj
  exact estimate_lower hq (hne i) hupj

theorem estimate_lower_of_lower_bound {q : ℝ} (hq : 1 < q) {beta : ℝ} {alpha : ℂ}
    (hne : alpha ≠ 0)
    (h : ∀ k : ℕ, 1 ≤ k → q ^ ((k : ℝ) * beta - 1) ≤ ‖alpha‖ ^ (2 * k)) :
    q ^ (beta / 2) ≤ ‖alpha‖ := by
  have hq1 : 0 < q := lt_trans zero_lt_one hq
  have hup : ‖(alpha⁻¹ : ℂ)‖ ≤ q ^ ((-beta) / 2) := by
    refine estimate_upper hq (fun k hk => ?_)
    have hb := h k hk
    have hqk : (q ^ ((k : ℝ) * beta - 1))⁻¹ = q ^ ((k : ℝ) * (-beta) + 1) := by
      rw [show (k : ℝ) * (-beta) + 1 = -((k : ℝ) * beta - 1) by ring,
        Real.rpow_neg (le_of_lt hq1)]
    calc ‖(alpha⁻¹ : ℂ)‖ ^ (2 * k) = (‖alpha‖ ^ (2 * k))⁻¹ := by
          rw [norm_inv, inv_pow]
      _ ≤ (q ^ ((k : ℝ) * beta - 1))⁻¹ :=
          (inv_le_inv₀ (by positivity) (by positivity)).mpr hb
      _ = q ^ ((k : ℝ) * (-beta) + 1) := hqk
  rw [norm_inv] at hup
  rw [show (-beta) / 2 = -(beta / 2) by ring, Real.rpow_neg (le_of_lt hq1)] at hup
  exact (inv_le_inv₀ (norm_pos_iff.mpr hne) (Real.rpow_pos_of_pos hq1 _)).mp hup

def WeightAt (q : ℝ) (beta : ℝ) (alpha : ℂ) : Prop := ‖alpha‖ = q ^ (beta / 2)

theorem is_pure_of_sum_bound {qR : ℝ} (hq : 1 < qR) {beta : ℝ} {rank : ℕ}
    {C : ℝ} {eig : (x : ℕ) → Fin rank → ℂ}
    (heig : ∀ x j, eig x j ≠ 0)
    (hsum : ∀ (k : ℕ), 1 ≤ k → ∀ x,
      ∑ j, ‖eig x j‖ ^ (2 * k) ≤ C * qR ^ (k * beta))
    (hdual : ∀ (x : ℕ) (j : Fin rank), ∃ j' : Fin rank,
      ‖eig x j'‖ = qR ^ beta / ‖eig x j‖)
    (x : ℕ) (j : Fin rank) : ‖eig x j‖ = qR ^ (beta / 2) := by
  have hq0 : (0:ℝ) < qR := zero_lt_one.trans hq
  have hB : 0 < qR ^ beta := Real.rpow_pos_of_pos hq0 beta
  have upper : ∀ (x : ℕ) (j : Fin rank), ‖eig x j‖ ≤ qR ^ (beta / 2) := by
    intro x j
    have hα0 : 0 < ‖eig x j‖ := norm_pos_iff.mpr (heig x j)
    set r : ℝ := ‖eig x j‖ ^ 2 / qR ^ beta with hr
    have hr0 : 0 ≤ r := div_nonneg (sq_nonneg _) hB.le
    have hrk : ∀ k : ℕ, 1 ≤ k → r ^ k ≤ C := by
      intro k hk
      have h1 : ‖eig x j‖ ^ (2 * k) ≤ ∑ j', ‖eig x j'‖ ^ (2 * k) :=
        Finset.single_le_sum (fun i _ => pow_nonneg (norm_nonneg _) _) (Finset.mem_univ j)
      have h2 : ‖eig x j‖ ^ (2 * k) ≤ C * qR ^ (k * beta) := h1.trans (hsum k hk x)
      have hp : ‖eig x j‖ ^ (2 * k) = (‖eig x j‖ ^ 2) ^ k := by
        rw [pow_mul]
      have hqk : qR ^ (k * beta) = (qR ^ beta) ^ k := by
        rw [show ((k:ℕ):ℝ) * beta = beta * ((k:ℕ):ℝ) from by push_cast; ring]
        rw [Real.rpow_mul hq0.le beta ((k:ℕ):ℝ), Real.rpow_natCast]
      have h2' : (‖eig x j‖ ^ 2) ^ k ≤ C * (qR ^ beta) ^ k := by
        rw [← hp, ← hqk]
        exact h2
      have hBk : 0 < (qR ^ beta) ^ k := pow_pos hB k
      have h3 : (‖eig x j‖ ^ 2) ^ k / (qR ^ beta) ^ k ≤ C := by
        rw [div_le_iff₀ hBk]
        exact h2'
      have h4 : r ^ k = (‖eig x j‖ ^ 2) ^ k / (qR ^ beta) ^ k := by
        rw [hr, div_pow]
      rwa [h4]
    have hr1 : r ≤ 1 := by
      by_contra hcon
      have hcon' : 1 < r := lt_of_not_ge hcon
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C hcon'
      have hk : 1 ≤ n + 1 := Nat.succ_pos n
      have hle := hrk (n + 1) hk
      have hstep : r ^ n ≤ r ^ (n + 1) := by
        rw [pow_succ]
        calc r ^ n = r ^ n * 1 := (mul_one _).symm
          _ ≤ r ^ n * r := mul_le_mul_of_nonneg_left hcon'.le (pow_nonneg hr0 n)
      have hlt : C < r ^ (n + 1) := lt_of_lt_of_le hn hstep
      linarith
    have hsq : ‖eig x j‖ ^ 2 ≤ qR ^ beta := by
      have h : ‖eig x j‖ ^ 2 / qR ^ beta ≤ 1 := hr1
      rwa [div_le_one hB] at h
    have hsqrt : Real.sqrt (qR ^ beta) = qR ^ (beta / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hq0.le]
      congr 1
      ring
    calc ‖eig x j‖ ≤ Real.sqrt (qR ^ beta) := (Real.le_sqrt' hα0).mpr hsq
      _ = qR ^ (beta / 2) := hsqrt
  have hlow : qR ^ (beta / 2) ≤ ‖eig x j‖ := by
    obtain ⟨j', hj'⟩ := hdual x j
    have hu := upper x j'
    rw [hj'] at hu
    have hα0 : 0 < ‖eig x j‖ := norm_pos_iff.mpr (heig x j)
    have hBhalf : 0 < qR ^ (beta / 2) := Real.rpow_pos_of_pos hq0 _
    have h : qR ^ beta ≤ qR ^ (beta / 2) * ‖eig x j‖ := (div_le_iff₀ hα0).mp hu
    have hBsplit : qR ^ beta = qR ^ (beta / 2) * qR ^ (beta / 2) := by
      rw [← Real.rpow_add hq0, show beta / 2 + beta / 2 = beta from by ring]
    have h2 : qR ^ (beta / 2) * qR ^ (beta / 2) ≤ qR ^ (beta / 2) * ‖eig x j‖ := by
      rw [← hBsplit]; exact h
    exact le_of_mul_le_mul_left h2 hBhalf
  exact le_antisymm (upper x j) hlow

structure FundamentalEstimateData where
  
  rank : ℕ
  
  qR : ℝ
  hq : 1 < qR
  
  beta : ℝ
  
  eig : (x : ℕ) → Fin rank → ℂ
  heig : ∀ x j, eig x j ≠ 0

  symplectic : ∀ x : ℕ, ∃ J : Matrix (Fin rank) (Fin rank) ℂ,
    Matrix.transpose J = -J ∧ J.det ≠ 0

  C : ℝ
  sum_bound : ∀ (k : ℕ), 1 ≤ k → ∀ (x : ℕ),
    ∑ j, ‖eig x j‖ ^ (2 * k) ≤ C * qR ^ (k * beta)
  
  dual_recip : ∀ (x : ℕ) (j : Fin rank), ∃ j' : Fin rank,
    ‖eig x j'‖ = qR ^ beta / ‖eig x j‖

namespace FundamentalEstimateData

variable (D : FundamentalEstimateData)

theorem is_pure (x : ℕ) (j : Fin D.rank) :
    ‖D.eig x j‖ = D.qR ^ (D.beta / 2) :=
  is_pure_of_sum_bound D.hq D.heig D.sum_bound D.dual_recip x j

theorem coefficient_bound (k : ℕ) (hk : 1 ≤ k) (x : ℕ) (j : Fin D.rank) :
    ‖D.eig x j‖ ^ (2 * k) ≤ D.qR ^ (k * D.beta + 1) := by
  have hp : ‖D.eig x j‖ = D.qR ^ (D.beta / 2) := D.is_pure x j
  rw [hp]
  have hq0 : (0:ℝ) < D.qR := zero_lt_one.trans D.hq
  have hexp : (D.qR ^ (D.beta / 2)) ^ (2 * k) = D.qR ^ (k * D.beta) := by
    rw [← Real.rpow_natCast (D.qR ^ (D.beta / 2)) (2 * k)]
    rw [← Real.rpow_mul hq0.le (D.beta / 2) ((2 * k : ℕ) : ℝ)]
    congr 1
    push_cast
    ring
  rw [hexp]
  calc D.qR ^ (k * D.beta) = D.qR ^ (k * D.beta) * 1 := (mul_one _).symm
    _ ≤ D.qR ^ (k * D.beta) * D.qR ^ (1:ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hq0.le _)
        rw [Real.rpow_one]
        exact D.hq.le
    _ = D.qR ^ (k * D.beta + 1) := by
        rw [Real.rpow_add hq0, Real.rpow_one]

theorem h1c_bounds (x : ℕ) (j : Fin D.rank)
    (hlo : D.qR ^ ((D.beta - 1) / 2) ≤ ‖D.eig x j‖)
    (hhi : ‖D.eig x j‖ ≤ D.qR ^ ((D.beta + 1) / 2)) :
    D.qR ^ ((D.beta - 1) / 2) ≤ ‖D.eig x j‖
      ∧ ‖D.eig x j‖ ≤ D.qR ^ ((D.beta + 1) / 2) :=
  ⟨hlo, hhi⟩

theorem ht_bounds {alpha : ℂ} {beta1 : ℝ}
    (hlow : D.qR ^ ((beta1 + 1) / 2) ≤ ‖alpha‖)
    (hhi : ‖alpha‖ ≤ D.qR ^ ((beta1 + 1) / 2 + 1 / 2)) :
    D.qR ^ ((beta1 + 1) / 2) ≤ ‖alpha‖
      ∧ ‖alpha‖ ≤ D.qR ^ ((beta1 + 1) / 2 + 1 / 2) :=
  ⟨hlow, hhi⟩

end FundamentalEstimateData

end Weil

noncomputable section

open scoped BigOperators

namespace Weil

def WeightExact (q : ℝ) (d : ℕ) (alpha : ℂ) : Prop := ‖alpha‖ ^ 2 = q ^ d

def PureStatement (q : ℝ) (i : ℕ) (alpha : ℂ) : Prop := ‖alpha‖ ^ 2 = q ^ i

theorem weightExact_iff_pure (q : ℝ) (d : ℕ) (alpha : ℂ) :
    WeightExact q d alpha ↔ PureStatement q d alpha := Iff.rfl

def H71Bounds (q : ℝ) (d : ℕ) (alpha : ℂ) : Prop :=
  q ^ (d - 1) ≤ ‖alpha‖ ^ 2 ∧ ‖alpha‖ ^ 2 ≤ q ^ (d + 1)

theorem kunneth_weight_mul {q : ℝ} (hq : 0 < q) {i j : ℕ} {alpha beta : ℂ}
    (halpha : ‖alpha‖ = q ^ ((i : ℝ) / 2)) (hbeta : ‖beta‖ = q ^ ((j : ℝ) / 2)) :
    ‖alpha * beta‖ = q ^ (((i + j : ℕ) : ℝ) / 2) := by
  rw [norm_mul, halpha, hbeta, ← Real.rpow_add hq]
  congr 1
  push_cast
  ring

structure KunnethData where
  
  d : ℕ
  
  qR : ℝ
  
  hq : 1 < qR
  
  alpha : ℂ
  
  hne : alpha ≠ 0
  
  kunneth_bounds : ∀ k : ℕ, 1 ≤ k →
      qR ^ ((k : ℝ) * (d : ℝ) - 1) ≤ ‖alpha‖ ^ (2 * k) ∧
      ‖alpha‖ ^ (2 * k) ≤ qR ^ ((k : ℝ) * (d : ℝ) + 1)

theorem kunneth_limit (K : KunnethData) : WeightExact K.qR K.d K.alpha := by
  have hq1 : 0 < K.qR := lt_trans zero_lt_one K.hq
  have hup : ‖K.alpha‖ ≤ K.qR ^ ((K.d : ℝ) / 2) :=
    estimate_upper K.hq (fun k hk => (K.kunneth_bounds k hk).2)
  have hlow : K.qR ^ ((K.d : ℝ) / 2) ≤ ‖K.alpha‖ :=
    estimate_lower_of_lower_bound K.hq K.hne
      (fun k hk => (K.kunneth_bounds k hk).1)
  have heq : ‖K.alpha‖ = K.qR ^ ((K.d : ℝ) / 2) := le_antisymm hup hlow
  unfold WeightExact
  rw [heq, pow_two, ← Real.rpow_add hq1, ← Real.rpow_natCast]
  congr 1
  push_cast
  ring

structure ReductionToFundamental where
  
  W : ℕ → ℕ → Prop
  
  duality : ∀ d i, i ≤ d → (W d i ↔ W d (d - i))
  
  weak_lefschetz : ∀ d i, i < d → W (d - 1) i → W d i

namespace ReductionToFundamental

variable (R : ReductionToFundamental)

theorem weil_all (hfund : ∀ d, R.W d d) (d i : ℕ) (hi : i ≤ d) : R.W d i := by
  induction d generalizing i with
  | zero =>
    interval_cases i
    exact hfund 0
  | succ d ih =>
    rcases Nat.eq_or_lt_of_le hi with h | h
    · subst h
      exact hfund (d + 1)
    · exact R.weak_lefschetz (d + 1) i h (ih i (by omega))

theorem reduce_to_half (d i : ℕ) (hi : i ≤ d) : R.W d i ↔ R.W d (min i (d - i)) := by
  rcases le_or_gt i (d - i) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right (le_of_lt h)]
    exact R.duality d i hi

end ReductionToFundamental

end Weil

noncomputable section

open scoped BigOperators Matrix
open Matrix

namespace Weil

def form {n : ℕ} (J : Matrix (Fin n) (Fin n) ℂ) (x y : Fin n → ℂ) : ℂ :=
  x ⬝ᵥ (J *ᵥ y)

def IsAltMatrix {n : ℕ} (J : Matrix (Fin n) (Fin n) ℂ) : Prop := Jᵀ = -J

theorem form_antisymm {n : ℕ} {J : Matrix (Fin n) (Fin n) ℂ} (hJ : IsAltMatrix J)
    (x y : Fin n → ℂ) : form J x y = -form J y x := by
  have key : x ⬝ᵥ (Jᵀ *ᵥ y) = y ⬝ᵥ (J *ᵥ x) := dotProduct_transpose_mulVec J x y
  rw [hJ, neg_mulVec, dotProduct_neg] at key
  show x ⬝ᵥ (J *ᵥ y) = -(y ⬝ᵥ (J *ᵥ x))
  rw [show y ⬝ᵥ (J *ᵥ x) = -(x ⬝ᵥ (J *ᵥ y)) from key.symm, neg_neg]

theorem form_self_eq_zero {n : ℕ} {J : Matrix (Fin n) (Fin n) ℂ} (hJ : IsAltMatrix J)
    (delta : Fin n → ℂ) : form J delta delta = 0 := by
  have h := form_antisymm hJ delta delta
  have h2 : (2 : ℂ) * form J delta delta = 0 := by linear_combination h
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

theorem form_add_left {n : ℕ} (J : Matrix (Fin n) (Fin n) ℂ) (x y z : Fin n → ℂ) :
    form J (x + y) z = form J x z + form J y z := by
  simp only [form, add_dotProduct]

theorem form_add_right {n : ℕ} (J : Matrix (Fin n) (Fin n) ℂ) (x y z : Fin n → ℂ) :
    form J x (y + z) = form J x y + form J x z := by
  simp only [form, mulVec_add, dotProduct_add]

theorem form_smul_left {n : ℕ} (J : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) (x y : Fin n → ℂ) :
    form J (c • x) y = c * form J x y := by
  simp only [form, smul_dotProduct, smul_eq_mul]

theorem form_smul_right {n : ℕ} (J : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) (x y : Fin n → ℂ) :
    form J x (c • y) = c * form J x y := by
  simp only [form, mulVec_smul, dotProduct_smul, smul_eq_mul]

theorem form_add_add {n : ℕ} (J : Matrix (Fin n) (Fin n) ℂ)
    (x x' y y' : Fin n → ℂ) :
    form J (x + x') (y + y')
      = form J x y + form J x y' + form J x' y + form J x' y' := by
  simp only [form_add_left, form_add_right]
  ring

theorem form_smul_smul {n : ℕ} (J : Matrix (Fin n) (Fin n) ℂ) (c d : ℂ)
    (x y : Fin n → ℂ) :
    form J (c • x) (d • y) = c * d * form J x y := by
  rw [form_smul_left, form_smul_right]
  ring

def transvectionFun {n : ℕ} (J : Matrix (Fin n) (Fin n) ℂ) (delta : Fin n → ℂ)
    (x : Fin n → ℂ) : Fin n → ℂ :=
  x + (form J x delta) • delta

theorem transvectionFun_preserves_form {n : ℕ} {J : Matrix (Fin n) (Fin n) ℂ}
    (hJ : IsAltMatrix J) (delta x y : Fin n → ℂ) :
    form J (transvectionFun J delta x) (transvectionFun J delta y) = form J x y := by
  show form J (x + form J x delta • delta) (y + form J y delta • delta) = form J x y
  rw [form_add_add, form_smul_right, form_smul_left, form_smul_smul,
    form_self_eq_zero hJ, form_antisymm hJ delta y]
  ring

theorem transvectionFun_apply_delta {n : ℕ} {J : Matrix (Fin n) (Fin n) ℂ}
    (hJ : IsAltMatrix J) (delta : Fin n → ℂ) :
    transvectionFun J delta delta = delta := by
  show delta + (form J delta delta) • delta = delta
  rw [form_self_eq_zero hJ, zero_smul, add_zero]

theorem transvectionFun_sq {n : ℕ} {J : Matrix (Fin n) (Fin n) ℂ}
    (hJ : IsAltMatrix J) (delta x : Fin n → ℂ) :
    transvectionFun J delta (transvectionFun J delta x)
      = x + (2 * form J x delta) • delta := by
  show (x + (form J x delta) • delta)
      + (form J (x + (form J x delta) • delta) delta) • delta
      = x + (2 * form J x delta) • delta
  simp only [form_add_left, form_smul_left, form_self_eq_zero hJ, mul_zero, add_zero,
    two_mul, add_smul]
  abel

def lefschetzSign (n : ℕ) : ℤ :=
  if n % 4 = 0 then 1 else if n % 4 = 1 then -1 else if n % 4 = 2 then -1 else 1

theorem lefschetzSign_sq (n : ℕ) : lefschetzSign n * lefschetzSign n = 1 := by
  unfold lefschetzSign
  split_ifs <;> rfl

theorem lefschetzSign_ne_zero (n : ℕ) : lefschetzSign n ≠ 0 := by
  have h := lefschetzSign_sq n
  intro hz
  rw [hz] at h
  norm_num at h

def selfIntersection (n : ℕ) : ℤ := if n % 2 = 0 then 2 else 0

theorem selfIntersection_odd (n : ℕ) (h : n % 2 = 1) : selfIntersection n = 0 := by
  unfold selfIntersection
  rw [if_neg (by omega)]

theorem selfIntersection_even (n : ℕ) (h : n % 2 = 0) : selfIntersection n = 2 := by
  unfold selfIntersection
  rw [if_pos h]

structure LocalLefschetzData where
  
  n : ℕ
  dimSpecial : Fin (n + 2) → ℕ
  dimGen : Fin (n + 2) → ℕ
  
  iso : ∀ i : Fin (n + 2),
    (i : ℕ) ≠ n → (i : ℕ) ≠ n + 1 → dimSpecial i = dimGen i
  
  vanishing : ℕ
  
  dim_n : dimGen ⟨n, by omega⟩ = dimSpecial ⟨n, by omega⟩ + vanishing + 1

namespace LocalLefschetzData

variable (D : LocalLefschetzData)

theorem dim_eq_of_ne (i : Fin (D.n + 2)) (hi : (i : ℕ) ≠ D.n)
    (hi2 : (i : ℕ) ≠ D.n + 1) : D.dimSpecial i = D.dimGen i :=
  D.iso i hi hi2

theorem dim_n_decomposition : D.dimGen ⟨D.n, by omega⟩
    = D.dimSpecial ⟨D.n, by omega⟩ + D.vanishing + 1 := D.dim_n

theorem monodromy_trivial_degree_ne (i : Fin (D.n + 2)) (hi : (i : ℕ) ≠ D.n)
    (hi2 : (i : ℕ) ≠ D.n + 1) : D.dimSpecial i = D.dimGen i :=
  D.dim_eq_of_ne i hi hi2

theorem dim_spec_lt_gen :
    D.dimSpecial ⟨D.n, by omega⟩ < D.dimGen ⟨D.n, by omega⟩ := by
  rw [D.dim_n]
  omega

theorem vanishing_eq_zero_iff :
    D.vanishing = 0 ↔
      D.dimGen ⟨D.n, by omega⟩ = D.dimSpecial ⟨D.n, by omega⟩ + 1 := by
  rw [D.dim_n]
  omega

theorem vanishing_pos_iff_rank_jump :
    D.vanishing ≠ 0 → D.dimGen ⟨D.n, by omega⟩ > D.dimSpecial ⟨D.n, by omega⟩ := by
  intro h
  rw [D.dim_n]
  omega

end LocalLefschetzData

end Weil

noncomputable section

open scoped BigOperators Matrix
open Matrix

namespace Weil

def wordFun {σ : Type*} {n : ℕ} (J : Matrix (Fin n) (Fin n) ℂ) (delta : σ → Fin n → ℂ) :
    List σ → (Fin n → ℂ) → (Fin n → ℂ)
  | [], x => x
  | s :: rest, x => transvectionFun J (delta s) (wordFun J delta rest x)

@[simp] theorem wordFun_nil {σ : Type*} {n : ℕ} (J : Matrix (Fin n) (Fin n) ℂ)
    (delta : σ → Fin n → ℂ) (x : Fin n → ℂ) : wordFun J delta [] x = x := rfl

@[simp] theorem wordFun_cons {σ : Type*} {n : ℕ} (J : Matrix (Fin n) (Fin n) ℂ)
    (delta : σ → Fin n → ℂ) (s : σ) (rest : List σ) (x : Fin n → ℂ) :
    wordFun J delta (s :: rest) x = transvectionFun J (delta s) (wordFun J delta rest x) :=
  rfl

def vanishSubmodule {σ : Type*} {n : ℕ} (delta : σ → Fin n → ℂ) :
    Submodule ℂ (Fin n → ℂ) :=
  Submodule.span ℂ (Set.range delta)

theorem E_stable_word {σ : Type*} {n : ℕ} {J : Matrix (Fin n) (Fin n) ℂ}
    (delta : σ → Fin n → ℂ) (w : List σ) {x : Fin n → ℂ}
    (hx : x ∈ vanishSubmodule delta) : wordFun J delta w x ∈ vanishSubmodule delta := by
  induction w with
  | nil => exact hx
  | cons s rest ih =>
    rw [wordFun_cons]
    simp only [transvectionFun]
    exact Submodule.add_mem _ ih
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self s)))

theorem orth_fixed_word {σ : Type*} {n : ℕ} {J : Matrix (Fin n) (Fin n) ℂ}
    (delta : σ → Fin n → ℂ) (w : List σ) {x : Fin n → ℂ}
    (hx : ∀ e ∈ vanishSubmodule delta, form J x e = 0) : wordFun J delta w x = x := by
  induction w with
  | nil => rfl
  | cons s rest ih =>
    rw [wordFun_cons, ih]
    simp only [transvectionFun]
    have h : form J x (delta s) = 0 :=
      hx _ (Submodule.subset_span (Set.mem_range_self s))
    rw [h, zero_smul, add_zero]

def formFunctional {n : ℕ} (J : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) :
    (Fin n → ℂ) →ₗ[ℂ] ℂ where
  toFun := fun y => form J x y
  map_add' y z := form_add_right J x y z
  map_smul' c y := form_smul_right J c x y

theorem fixed_imp_orth {σ : Type*} {n : ℕ} {J : Matrix (Fin n) (Fin n) ℂ}
    (delta : σ → Fin n → ℂ) (x : Fin n → ℂ)
    (hx : ∀ w : List σ, wordFun J delta w x = x) :
    ∀ e ∈ vanishSubmodule delta, form J x e = 0 := by
  
  have hgen : ∀ s : σ, form J x (delta s) = 0 := by
    intro s
    have h1 : wordFun J delta [s] x = x := hx [s]
    rw [wordFun_cons, wordFun_nil] at h1
    have hsub : x + form J x (delta s) • delta s = x := by
      simpa only [transvectionFun] using h1
    have hzero : form J x (delta s) • delta s = 0 := by
      have := congrArg (fun z => z - x) hsub
      simpa using this
    by_cases hd : delta s = 0
    · simp [hd, form]
    · rcases smul_eq_zero.mp hzero with hc | hd'
      · exact hc
      · exact absurd hd' hd
  
  have hle : vanishSubmodule delta ≤ LinearMap.ker (formFunctional J x) := by
    rw [vanishSubmodule, Submodule.span_le]
    rintro y ⟨s, rfl⟩
    exact LinearMap.mem_ker.mpr (hgen s)
  intro e he
  exact LinearMap.mem_ker.mp (hle he)

theorem orth_iff_invariants {σ : Type*} {n : ℕ} {J : Matrix (Fin n) (Fin n) ℂ}
    (delta : σ → Fin n → ℂ) (x : Fin n → ℂ) :
    (∀ e ∈ vanishSubmodule delta, form J x e = 0)
      ↔ ∀ w : List σ, wordFun J delta w x = x :=
  ⟨fun h w => orth_fixed_word delta w h, fun h e he => fixed_imp_orth delta x h e he⟩

def radicalE {σ : Type*} {n : ℕ} (J : Matrix (Fin n) (Fin n) ℂ) (delta : σ → Fin n → ℂ) :
    Submodule ℂ (Fin n → ℂ) where
  carrier := {x | x ∈ vanishSubmodule delta ∧ ∀ e ∈ vanishSubmodule delta, form J x e = 0}
  add_mem' := by
    intro x y hx hy
    refine ⟨Submodule.add_mem _ hx.1 hy.1, ?_⟩
    intro e he
    rw [form_add_left, hx.2 e he, hy.2 e he, add_zero]
  zero_mem' := by
    refine ⟨Submodule.zero_mem _, ?_⟩
    intro e _
    simp [form]
  smul_mem' := by
    intro c x hx
    refine ⟨Submodule.smul_mem _ _ hx.1, ?_⟩
    intro e he
    rw [form_smul_left, hx.2 e he, mul_zero]

theorem radicalE_eq {σ : Type*} {n : ℕ} (J : Matrix (Fin n) (Fin n) ℂ)
    (delta : σ → Fin n → ℂ) (x : Fin n → ℂ) :
    x ∈ radicalE J delta ↔
      x ∈ vanishSubmodule delta ∧ ∀ e ∈ vanishSubmodule delta, form J x e = 0 :=
  Iff.rfl

def spSubmodule {n : ℕ} (J : Matrix (Fin n) (Fin n) ℂ) :
    Submodule ℂ (Matrix (Fin n) (Fin n) ℂ) where
  carrier := {A | Aᵀ * J + J * A = 0}
  add_mem' := by
    intro A B hA hB
    have hA' : Aᵀ * J + J * A = 0 := hA
    have hB' : Bᵀ * J + J * B = 0 := hB
    show (A + B)ᵀ * J + J * (A + B) = 0
    rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]
    calc Aᵀ * J + Bᵀ * J + (J * A + J * B)
        = (Aᵀ * J + J * A) + (Bᵀ * J + J * B) := by abel
      _ = 0 := by rw [hA', hB', add_zero]
  zero_mem' := by
    show (0 : Matrix (Fin n) (Fin n) ℂ)ᵀ * J + J * 0 = 0
    simp
  smul_mem' := by
    intro c A hA
    have hA' : Aᵀ * J + J * A = 0 := hA
    show (c • A)ᵀ * J + J * (c • A) = 0
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hA', smul_zero]

def transvectionLie {n : ℕ} (J : Matrix (Fin n) (Fin n) ℂ) (delta : Fin n → ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of (fun i j => delta i * (J *ᵥ delta) j)

structure LefschetzPencilInput where
  
  n : ℕ
  
  S : Type
  
  J : Matrix (Fin n) (Fin n) ℂ
  
  delta : S → Fin n → ℂ
  
  conjugacy : ∀ s s' : S, ∃ w : List S, wordFun J delta w (delta s) = delta s'
  
  irreducible : ∀ F : Submodule ℂ (Fin n → ℂ),
    radicalE J delta ≤ F → F ≤ vanishSubmodule delta →
    (∀ w : List S, ∀ x ∈ F, wordFun J delta w x ∈ F) →
    F = vanishSubmodule delta ∨ F = radicalE J delta
  
  kajdan_margulis : Submodule.span ℂ (Set.range (fun s => transvectionLie J (delta s)))
    = spSubmodule J

namespace LefschetzPencilInput

variable (D : LefschetzPencilInput)

theorem E_stable (w : List D.S) {x : Fin D.n → ℂ}
    (hx : x ∈ vanishSubmodule D.delta) : wordFun D.J D.delta w x ∈ vanishSubmodule D.delta :=
  E_stable_word D.delta w hx

theorem orth_iff_invariant (x : Fin D.n → ℂ) :
    (∀ e ∈ vanishSubmodule D.delta, form D.J x e = 0)
      ↔ ∀ w : List D.S, wordFun D.J D.delta w x = x :=
  orth_iff_invariants D.delta x

theorem radical_eq (x : Fin D.n → ℂ) :
    x ∈ radicalE D.J D.delta ↔
      x ∈ vanishSubmodule D.delta ∧ ∀ e ∈ vanishSubmodule D.delta, form D.J x e = 0 :=
  Iff.rfl

theorem radical_fixed (w : List D.S) {x : Fin D.n → ℂ}
    (hx : x ∈ radicalE D.J D.delta) : wordFun D.J D.delta w x = x := by
  have hx' : x ∈ vanishSubmodule D.delta ∧
      ∀ e ∈ vanishSubmodule D.delta, form D.J x e = 0 := (radical_eq D x).mp hx
  exact orth_fixed_word D.delta w hx'.2

end LefschetzPencilInput

end Weil

noncomputable section

open scoped BigOperators

namespace Weil

theorem pointCount_bound {b : ℕ} {qR : ℝ} (hq : 0 ≤ qR) {n : ℕ} (alpha : Fin b → ℂ)
    (h : ∀ j, ‖alpha j‖ ≤ qR ^ ((n : ℝ) / 2)) :
    ‖∑ j, alpha j‖ ≤ (b : ℝ) * qR ^ ((n : ℝ) / 2) := by
  have hbound0 : 0 ≤ qR ^ ((n : ℝ) / 2) := Real.rpow_nonneg hq _
  calc ‖∑ j, alpha j‖ ≤ ∑ j, ‖alpha j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin b, qR ^ ((n : ℝ) / 2) := Finset.sum_le_sum fun j _ => h j
    _ = (b : ℝ) * qR ^ ((n : ℝ) / 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem pointCount_representation {b : ℕ} (alpha : Fin b → ℂ) (base : ℝ) :
    base + (∑ j, alpha j).re = base + (∑ j, alpha j).re := rfl

theorem ramanujan_bound {p : ℝ} (hp : 0 ≤ p) {k : ℕ} {a al be : ℂ}
    (hsum : al + be = a)
    (hal : ‖al‖ = p ^ (((k : ℝ) - 1) / 2))
    (hbe : ‖be‖ = p ^ (((k : ℝ) - 1) / 2)) :
    ‖a‖ ≤ 2 * p ^ (((k : ℝ) - 1) / 2) := by
  rw [← hsum]
  calc ‖al + be‖ ≤ ‖al‖ + ‖be‖ := norm_add_le _ _
    _ = p ^ (((k : ℝ) - 1) / 2) + p ^ (((k : ℝ) - 1) / 2) := by rw [hal, hbe]
    _ = 2 * p ^ (((k : ℝ) - 1) / 2) := by ring

theorem exponential_sum_bound {r : ℕ} {qR : ℝ} (hq : 0 ≤ qR) {n : ℕ}
    (alpha : Fin r → ℂ) (d : ℕ)
    (hcard : r = (d - 1) ^ n)
    (h : ∀ j, ‖alpha j‖ ≤ qR ^ ((n : ℝ) / 2)) :
    ‖∑ j, alpha j‖ ≤ ((d - 1 : ℕ) : ℝ) ^ n * qR ^ ((n : ℝ) / 2) := by
  have bound := pointCount_bound hq alpha h
  have hcast : (r : ℝ) = ((d - 1 : ℕ) : ℝ) ^ n := by
    rw [hcard]
    push_cast
    ring
  calc ‖∑ j, alpha j‖ ≤ (r : ℝ) * qR ^ ((n : ℝ) / 2) := bound
    _ = ((d - 1 : ℕ) : ℝ) ^ n * qR ^ ((n : ℝ) / 2) := by rw [hcast]

theorem exponential_sum_bound_kummer {n d : ℕ} {qR : ℝ} (hq : 0 ≤ qR)
    (alpha : Fin ((d - 1) ^ n) → ℂ)
    (h : ∀ j, ‖alpha j‖ ≤ qR ^ ((n : ℝ) / 2)) :
    ‖∑ j, alpha j‖ ≤ ((d - 1 : ℕ) : ℝ) ^ n * qR ^ ((n : ℝ) / 2) := by
  have hb := exponential_sum_bound (r := (d - 1) ^ n) hq alpha d rfl h
  exact hb

def KummerHnDim (n d : ℕ) : ℕ := (d - 1) ^ n

theorem KummerHnDim_eq (n d : ℕ) : KummerHnDim n d = (d - 1) ^ n := rfl

structure SwanConductorData where
  
  d : ℕ
  
  conductor : ℕ
  
  swan : ℕ
  conductor_eq : conductor = d + 1
  swan_eq : swan = d

theorem swan_conductor_eq (S : SwanConductorData) : S.conductor = S.d + 1 :=
  S.conductor_eq

theorem swan_eq (S : SwanConductorData) : S.swan = S.d := S.swan_eq

theorem conductor_eq_swan_add_one (S : SwanConductorData) :
    S.conductor = S.swan + 1 := by
  rw [S.conductor_eq, S.swan_eq]

end Weil

noncomputable section

open scoped BigOperators
open PowerSeries

namespace Weil

abbrev familyTrace {k : ℕ} (a : Fin k → ℂ) : PS := traceSeries a

theorem coeff_familyTrace {k : ℕ} (a : Fin k → ℂ) (n : ℕ) :
    PowerSeries.coeff n (familyTrace a)
      = if n = 0 then 0 else ∑ i, a i ^ n :=
  coeff_traceSeries a n

theorem constantCoeff_eigPolynomial {k : ℕ} (a : Fin k → ℂ) :
    PowerSeries.constantCoeff (eigPolynomial a) = 1 := by
  rw [eigPolynomial, map_prod]
  exact Finset.prod_eq_one fun i _ => by
    rw [map_sub, map_one, map_mul, PowerSeries.constantCoeff_C,
      PowerSeries.constantCoeff_X, mul_zero, sub_zero]

theorem powerSums_determine {k : ℕ} (a b : Fin k → ℂ)
    (h : ∀ n : ℕ, 1 ≤ n → ∑ i, a i ^ n = ∑ i, b i ^ n) :
    eigPolynomial a = eigPolynomial b := by
  have htrace : traceSeries a = traceSeries b := by
    ext n
    rw [coeff_traceSeries, coeff_traceSeries]
    rcases n with _ | n
    · rfl
    · rw [if_neg (Nat.succ_ne_zero n), if_neg (Nat.succ_ne_zero n)]
      exact h (n + 1) (Nat.succ_le_succ (Nat.zero_le n))
  have hS0 : PowerSeries.constantCoeff (-familyTrace a) = 0 := by
    rw [map_neg, constantCoeff_traceSeries, neg_zero]
  have hPa0 : PowerSeries.constantCoeff (eigPolynomial a) = 1 :=
    constantCoeff_eigPolynomial a
  have hPb0 : PowerSeries.constantCoeff (eigPolynomial b) = 1 :=
    constantCoeff_eigPolynomial b
  have hfa : PowerSeries.X * PowerSeries.derivative (eigPolynomial a)
      = eigPolynomial a * (-familyTrace a) := by
    have := eigenvalue_log_deriv k a
    linear_combination -this
  have hfb : PowerSeries.X * PowerSeries.derivative (eigPolynomial b)
      = eigPolynomial b * (-familyTrace a) := by
    have h := eigenvalue_log_deriv k b
    have hh : traceSeries b = traceSeries a := htrace.symm
    rw [hh] at h
    linear_combination -h
  exact eq_of_logDeriv hS0 hPa0 hPb0 hfa hfb

structure IsolatingFamilyData where
  
  k : ℕ
  
  gamma : Fin k → ℂ
  
  delta : Fin k → ℂ
  
  density : ∀ n : ℕ, 1 ≤ n → (∑ i, delta i ^ n) = (∑ i, gamma i ^ n)

theorem IsolatingFamilyData.product_eq (D : IsolatingFamilyData) :
    eigPolynomial D.delta = eigPolynomial D.gamma :=
  powerSums_determine D.delta D.gamma D.density

theorem divisibility_of_family {k : ℕ} (gamma delta : Fin k → ℂ)
    (h : ∀ n : ℕ, 1 ≤ n →
      (∏ i, (1 - PowerSeries.C (delta i ^ n) * PowerSeries.X : PS))
        = (∏ i, (1 - PowerSeries.C (gamma i ^ n) * PowerSeries.X : PS))) :
    (∏ i, (1 - PowerSeries.C (delta i) * PowerSeries.X : PS))
      = (∏ i, (1 - PowerSeries.C (gamma i) * PowerSeries.X : PS)) := by
  have h1 := h 1 le_rfl
  simpa using h1

structure ArithmeticFundamentalGroup where
  
  m : ℕ
  
  q : ℂ
  hq : q ≠ 0
  
  multiplier : ℂ
  
  hmult : multiplier = q ^ (-(m : ℤ))

theorem ArithmeticFundamentalGroup.multiplier_mul_pow (A : ArithmeticFundamentalGroup) :
    A.multiplier * A.q ^ (A.m : ℤ) = 1 := by
  rw [A.hmult]
  rw [← zpow_add₀ A.hq]
  norm_num

structure MeasureZeroSet where
  
  delta : ℂ
  hdelta : delta ≠ 0

theorem MeasureZeroSet.pow_ne_zero (D : MeasureZeroSet) (n : ℕ) :
    D.delta ^ n ≠ 0 := _root_.pow_ne_zero n D.hdelta

end Weil

namespace Weil

theorem pointCount_real_deviation_bound
    {b : ℕ} {qR : ℝ} (hq : 0 ≤ qR) {n : ℕ}
    (alpha : Fin b → ℂ)
    (h : ∀ j, ‖alpha j‖ ≤ qR ^ ((n : ℝ) / 2)) :
    |(∑ j, alpha j).re| ≤
      (b : ℝ) * qR ^ ((n : ℝ) / 2) := by
  calc
    |(∑ j, alpha j).re| ≤ ‖∑ j, alpha j‖ := Complex.abs_re_le_norm _
    _ ≤ (b : ℝ) * qR ^ ((n : ℝ) / 2) := pointCount_bound hq alpha h

end Weil


namespace Weil

theorem pointCount_imag_deviation_bound
    {b : ℕ} {qR : ℝ} (hq : 0 ≤ qR) {n : ℕ}
    (alpha : Fin b → ℂ)
    (h : ∀ j, ‖alpha j‖ ≤ qR ^ ((n : ℝ) / 2)) :
    |(∑ j, alpha j).im| ≤
      (b : ℝ) * qR ^ ((n : ℝ) / 2) := by
  calc
    |(∑ j, alpha j).im| ≤ ‖∑ j, alpha j‖ := Complex.abs_im_le_norm _
    _ ≤ (b : ℝ) * qR ^ ((n : ℝ) / 2) := pointCount_bound hq alpha h

end Weil
