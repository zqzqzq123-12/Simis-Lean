import Mathlib

namespace Source_012

def hf_n0034 {ι : Type} [DecidableEq ι] (b : ι → ι → ℤ) : ι → ι → ℤ :=
  fun i j => if i = j then 2 else -|b i j|

end Source_012

namespace Source_016

def hf_n0079 {n : Nat} (B : Fin n → Fin n → Int) : Prop :=
  (∀ i j : Fin n, (B i j = 0 ∧ B j i = 0) ∨ B i j * B j i < 0) ∧ ∀ i : Fin n, B i i = 0

end Source_016

namespace Source_017

def hf_n0080 {n : Nat} (B : Matrix (Fin n) (Fin n) Int) : Prop :=
  ∃ d : Fin n → Int, (∀ i, 0 < d i) ∧ ∀ i j, d i * B i j = -(d j * B j i)

end Source_017

namespace Source_019

def hf_n0083 (Tn I α β : Type) (Adj : Tn → I → Tn → Prop) (x : Tn → I → α) (M : Tn → I → (I → α) → β) (t t' : Tn) : Prop :=
  ∃ σ : Equiv.Perm I, (∀ i : I, x t' i = x t (σ i)) ∧ (∀ (j : I) (t₁ t₁' : Tn), Adj t (σ j) t₁ → Adj t' j t₁' → M t' j (x t') = M t (σ j) (x t) ∧ M t₁' j (x t') = M t₁ (σ j) (x t))

end Source_019

namespace Source_023

noncomputable def hf_n0104 {I : Type} [Fintype I] [DecidableEq I] {R : Type} [CommRing R] (L : (I → ℤ) →₀ R) : Finset (I → ℤ) :=
  L.support

end Source_023

namespace Source_026

def hf_n0004 (P : Type) (I : Type) [Fintype I] (X : I → ℕ) (b : I → ℕ) (pj : P → ℕ) (t : P) : ℕ := (
  pj t * ∏ i, (X i) ^ (b i)
)

end Source_026

namespace Source_027

def hf_n0026 {I J T : Type} (b : T → I → J → ℤ) (t : T) : I → J → ℤ := (
  b t
)

end Source_027

namespace Source_028

def hf_n0028 {n : Nat} (B : Matrix (Fin n) (Fin n) ℤ) (k : Fin n) : Matrix (Fin n) (Fin n) ℤ := (
  fun i j => if i = k ∨ j = k then -(B i j) else B i j + (|B i k| * B k j + B i k * |B k j|) / 2
)

end Source_028

namespace Source_029

def hf_n0077 (Tn I P : Type) (Monomial : Type) (family : (Tn × I) → Monomial) (isExchangeForm : ((Tn × I) → Monomial) → Prop) (axioms : ((Tn × I) → Monomial) → Prop) : Prop := (
  isExchangeForm family ∧ axioms family
)

end Source_029

namespace Source_030

def hf_n0098 (B : Matrix (Fin 3) (Fin 3) ℤ) (i : Fin 3) : Prop := (
  let c : Fin 3 → ℤ := fun k => if k = 0 then |B 1 2 * B 2 1| else if k = 1 then |B 0 2 * B 2 0| else |B 0 1 * B 1 0|
  let r : ℤ := |B 0 1 * B 1 2 * B 2 0|
  let cyclical : Prop := (B 0 0 = 0 ∧ B 1 1 = 0 ∧ B 2 2 = 0 ∧ 0 < B 0 1 ∧ B 0 2 < 0 ∧ B 1 0 < 0 ∧ 0 < B 1 2 ∧ 0 < B 2 0 ∧ B 2 1 < 0) ∨ (B 0 0 = 0 ∧ B 1 1 = 0 ∧ B 2 2 = 0 ∧ B 0 1 < 0 ∧ 0 < B 0 2 ∧ 0 < B 1 0 ∧ B 1 2 < 0 ∧ B 2 0 < 0 ∧ 0 < B 2 1)
  cyclical ∧ r > c i ∧ c i ≥ r / 2 ∧ r / 2 ≥ 6 ∧ ∀ j : Fin 3, j ≠ i → r / 2 ≥ c j ∧ c j ≥ 6
)

end Source_030

namespace ClusterVariableMutation

def mutateCoordinate {Index Value : Type*}
    [DecidableEq Index] (values : Index → Value)
    (changed : Index) (replacement : Value) : Index → Value :=
  Function.update values changed replacement

theorem unchanged_other_coordinate {Index Value : Type*}
    [DecidableEq Index] (values : Index → Value)
    (changed other : Index) (replacement : Value)
    (hne : other ≠ changed) :
    mutateCoordinate values changed replacement other = values other := by
  simp [mutateCoordinate, hne]

end ClusterVariableMutation

namespace PaperExtension

def node_n0048_tropicalAdd
    {Index : Type*}
    (left right : Index → ℤ) : Index → ℤ :=
  fun index => min (left index) (right index)

theorem node_n0048_tropicalAdd_idempotent
    {Index : Type*} (exponent : Index → ℤ) :
    node_n0048_tropicalAdd exponent exponent = exponent := by
  funext index
  simp [node_n0048_tropicalAdd]

end PaperExtension

namespace PaperProgress

theorem tropicalAdd_comm
    {Index : Type*} (a b : Index → ℤ) :
    PaperExtension.node_n0048_tropicalAdd a b =
      PaperExtension.node_n0048_tropicalAdd b a := by
  funext i
  simp [PaperExtension.node_n0048_tropicalAdd, min_comm]

theorem tropicalAdd_assoc
    {Index : Type*} (a b c : Index → ℤ) :
    PaperExtension.node_n0048_tropicalAdd
      (PaperExtension.node_n0048_tropicalAdd a b) c =
    PaperExtension.node_n0048_tropicalAdd a
      (PaperExtension.node_n0048_tropicalAdd b c) := by
  funext i
  simp [PaperExtension.node_n0048_tropicalAdd, min_assoc]

def tropicalMul {Index : Type*}
    (a b : Index → ℤ) : Index → ℤ :=
  fun i => a i + b i

theorem tropicalMul_left_distrib
    {Index : Type*} (a b c : Index → ℤ) :
    tropicalMul a (PaperExtension.node_n0048_tropicalAdd b c) =
      PaperExtension.node_n0048_tropicalAdd
        (tropicalMul a b) (tropicalMul a c) := by
  funext i
  change a i + min (b i) (c i) =
    min (a i + b i) (a i + c i)
  exact add_min (a i) (b i) (c i)

end PaperProgress

namespace PaperProgress

theorem coordinateMutation_restore
    {Index Value : Type*} [DecidableEq Index]
    (values : Index → Value) (changed : Index) (replacement : Value) :
    ClusterVariableMutation.mutateCoordinate
      (ClusterVariableMutation.mutateCoordinate values changed replacement)
      changed (values changed) = values := by
  funext other
  by_cases h : other = changed
  · subst other
    simp [ClusterVariableMutation.mutateCoordinate]
  · simp [ClusterVariableMutation.mutateCoordinate, h]

end PaperProgress

namespace PaperProgress

private theorem mutationCorrection_even (a b : ℤ) :
    ∃ c : ℤ, |a| * b + a * |b| = 2 * c := by
  by_cases ha : 0 ≤ a
  · by_cases hb : 0 ≤ b
    · refine ⟨a * b, ?_⟩
      rw [abs_of_nonneg ha, abs_of_nonneg hb]
      ring
    · have hb' : b ≤ 0 := le_of_not_ge hb
      refine ⟨0, ?_⟩
      rw [abs_of_nonneg ha, abs_of_nonpos hb']
      ring
  · have ha' : a ≤ 0 := le_of_not_ge ha
    by_cases hb : 0 ≤ b
    · refine ⟨0, ?_⟩
      rw [abs_of_nonpos ha', abs_of_nonneg hb]
      ring
    · have hb' : b ≤ 0 := le_of_not_ge hb
      refine ⟨-(a * b), ?_⟩
      rw [abs_of_nonpos ha', abs_of_nonpos hb']
      ring

private theorem mutationCorrection_neg (a b : ℤ) :
    (|a| * b + a * |b|) / 2 +
      (|(-a)| * (-b) + (-a) * |(-b)|) / 2 = 0 := by
  obtain ⟨c, hc⟩ := mutationCorrection_even a b
  have hneg : |(-a)| * (-b) + (-a) * |(-b)| =
      -( |a| * b + a * |b|) := by
    rw [abs_neg, abs_neg]
    ring
  rw [hneg, hc]
  omega

theorem matrixMutation_involutive
    {n : ℕ} (exchangeMatrix : Matrix (Fin n) (Fin n) ℤ)
    (direction : Fin n) :
    Source_028.hf_n0028 (Source_028.hf_n0028 exchangeMatrix direction)
      direction = exchangeMatrix := by
  ext i j
  by_cases hi : i = direction
  · subst i
    simp [Source_028.hf_n0028]
  by_cases hj : j = direction
  · subst j
    simp [Source_028.hf_n0028, hi]
  simp [Source_028.hf_n0028, hi, hj]
  have h := mutationCorrection_neg (exchangeMatrix i direction)
    (exchangeMatrix direction j)
  simp only [abs_neg, mul_neg, neg_mul] at h
  omega

end PaperProgress

namespace Cluster

open Matrix

variable {ι : Type*} [DecidableEq ι]

def IsSignSkewSymmetric (B : Matrix (ι) (ι) ℤ) : Prop :=
  ∀ i j, (B i j = 0 ∧ B j i = 0) ∨
    (0 < B i j ∧ B j i < 0) ∨ (B i j < 0 ∧ 0 < B j i)

theorem IsSignSkewSymmetric.diag {B : Matrix (ι) (ι) ℤ}
    (h : IsSignSkewSymmetric B) (i : ι) : B i i = 0 := by
  rcases h i i with ⟨h1, _⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact h1
  · exact absurd h1 (not_lt.mpr (le_of_lt h2))
  · exact absurd h2 (not_lt.mpr (le_of_lt h1))

def mutCoeff (x y : ℤ) : ℤ :=
  max x 0 * max y 0 - max (-x) 0 * max (-y) 0

@[simp] theorem mutCoeff_zero_right (x : ℤ) : mutCoeff x 0 = 0 := by
  unfold mutCoeff; simp

@[simp] theorem mutCoeff_zero_left (y : ℤ) : mutCoeff 0 y = 0 := by
  unfold mutCoeff; simp

theorem mutCoeff_comm (x y : ℤ) : mutCoeff x y = mutCoeff y x := by
  unfold mutCoeff
  rw [mul_comm (max x 0) (max y 0), mul_comm (max (-x) 0) (max (-y) 0)]

theorem mutCoeff_neg_neg (x y : ℤ) : mutCoeff (-x) (-y) = - mutCoeff x y := by
  unfold mutCoeff
  simp only [neg_neg]
  ring

theorem max_mul_zero (c x : ℤ) (hc : 0 < c) : max (c * x) 0 = c * max x 0 := by
  rw [max_def, max_def]
  by_cases hx : x ≤ 0
  · have hcx : c * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hc) hx
    simp [hx, hcx]
  · have hx0 : 0 < x := lt_of_not_ge hx
    have hcx : ¬ (c * x ≤ 0) := not_le.mpr (mul_pos hc hx0)
    simp [hx, hcx]

theorem mutCoeff_mul_left (c x y : ℤ) (hc : 0 < c) :
    mutCoeff (c * x) y = c * mutCoeff x y := by
  unfold mutCoeff
  rw [max_mul_zero c x hc, show -(c * x) = c * (-x) by ring, max_mul_zero c (-x) hc]
  ring

theorem mutCoeff_mul_right (c x y : ℤ) (hc : 0 < c) :
    mutCoeff x (c * y) = c * mutCoeff x y := by
  rw [mutCoeff_comm x (c * y), mutCoeff_mul_left c y x hc, mutCoeff_comm y x]

theorem mutCoeff_neg_swap (x y : ℤ) :
    mutCoeff (-x) y = - mutCoeff (-y) x := by
  unfold mutCoeff
  simp only [neg_neg]
  ring

theorem mutCoeff_eq_half (x y : ℤ) : 2 * mutCoeff x y = |x| * y + x * |y| := by
  unfold mutCoeff
  by_cases hx : 0 ≤ x
  · have hmx : max x 0 = x := max_eq_left hx
    have hmxn : max (-x) 0 = 0 := max_eq_right (by linarith)
    rw [hmx, hmxn, abs_of_nonneg hx]
    by_cases hy : 0 ≤ y
    · have hmy : max y 0 = y := max_eq_left hy
      have hmyn : max (-y) 0 = 0 := max_eq_right (by linarith)
      rw [hmy, hmyn, abs_of_nonneg hy]; ring
    · have hy' : y ≤ 0 := le_of_lt (lt_of_not_ge hy)
      have hmy : max y 0 = 0 := max_eq_right hy'
      have hmyn : max (-y) 0 = -y := max_eq_left (by linarith)
      rw [hmy, hmyn, abs_of_neg (lt_of_not_ge hy)]; ring
  · have hx' : x ≤ 0 := le_of_lt (lt_of_not_ge hx)
    have hmx : max x 0 = 0 := max_eq_right hx'
    have hmxn : max (-x) 0 = -x := max_eq_left (by linarith)
    rw [hmx, hmxn, abs_of_neg (lt_of_not_ge hx)]
    by_cases hy : 0 ≤ y
    · have hmy : max y 0 = y := max_eq_left hy
      have hmyn : max (-y) 0 = 0 := max_eq_right (by linarith)
      rw [hmy, hmyn, abs_of_nonneg hy]; ring
    · have hy' : y ≤ 0 := le_of_lt (lt_of_not_ge hy)
      have hmy : max y 0 = 0 := max_eq_right hy'
      have hmyn : max (-y) 0 = -y := max_eq_left (by linarith)
      rw [hmy, hmyn, abs_of_neg (lt_of_not_ge hy)]; ring

theorem mutCoeff_eq_zero_of_mul_nonpos {x y : ℤ} (h : x * y ≤ 0) :
    mutCoeff x y = 0 := by
  have h2 := mutCoeff_eq_half x y
  have hxy : |x| * y + x * |y| = 0 := by
    by_cases hx : 0 ≤ x
    · rw [abs_of_nonneg hx]
      rcases lt_or_eq_of_le hx with hx' | hx'
      · have hy : y ≤ 0 := by nlinarith
        rw [abs_of_nonpos hy]; ring
      · subst hx'; simp
    · have hx' : x < 0 := lt_of_not_ge hx
      have hy : 0 ≤ y := by nlinarith
      rw [abs_of_neg hx', abs_of_nonneg hy]; ring
  omega

theorem mutCoeff_of_nonneg {x y : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    mutCoeff x y = x * y := by
  have h := mutCoeff_eq_half x y
  rw [abs_of_nonneg hx, abs_of_nonneg hy] at h
  ring_nf at h
  omega

theorem mutCoeff_of_nonpos {x y : ℤ} (hx : x ≤ 0) (hy : y ≤ 0) :
    mutCoeff x y = - (x * y) := by
  have h := mutCoeff_eq_half x y
  rw [abs_of_nonpos hx, abs_of_nonpos hy] at h
  ring_nf at h
  omega

theorem mutCoeff_of_nonpos' {x y : ℤ} (hx : x ≤ 0) (hy : y ≤ 0) :
    mutCoeff x y = - ((-x) * (-y)) := by
  rw [mutCoeff_of_nonpos hx hy]; ring

def mutate (B : Matrix (ι) (ι) ℤ) (k : ι) : Matrix (ι) (ι) ℤ :=
  fun i j => if i = k ∨ j = k then - B i j else B i j + mutCoeff (B i k) (B k j)

theorem mutate_involutive (B : Matrix (ι) (ι) ℤ) (k : ι) :
    mutate (mutate B k) k = B := by
  ext i j
  by_cases hi : i = k
  · subst hi; simp [mutate]
  by_cases hj : j = k
  · subst hj; simp [mutate, hi]
  simp [mutate, hi, hj, mutCoeff_neg_neg]

def IsSkewSymmetrizable (B : Matrix (ι) (ι) ℤ) : Prop :=
  ∃ d : ι → ℕ, (∀ i, 0 < d i) ∧
    ∀ i j, (d i : ℤ) * B i j = - ((d j : ℤ) * B j i)

theorem isSignSkewSymmetric_of_skewSymmetrizable
    {B : Matrix (ι) (ι) ℤ} (h : IsSkewSymmetrizable B) :
    IsSignSkewSymmetric B := by
  obtain ⟨d, hdpos, hd⟩ := h
  intro i j
  have hdi : (0 : ℤ) < d i := by exact_mod_cast hdpos i
  have hdj : (0 : ℤ) < d j := by exact_mod_cast hdpos j
  have hij := hd i j
  rcases lt_trichotomy (B i j) 0 with hneg | hzero | hpos
  · have : 0 < B j i := by nlinarith
    exact Or.inr (Or.inr ⟨hneg, this⟩)
  · rw [hzero] at hij
    simp only [mul_zero, zero_eq_neg] at hij
    have : B j i = 0 := by
      rcases mul_eq_zero.mp hij with h | h
      · exact absurd h (ne_of_gt hdj)
      · exact h
    exact Or.inl ⟨hzero, this⟩
  · have : B j i < 0 := by nlinarith
    exact Or.inr (Or.inl ⟨hpos, this⟩)

theorem mutate_diag {B : Matrix (ι) (ι) ℤ} (h : IsSignSkewSymmetric B)
    (k i : ι) : mutate B k i i = 0 := by
  by_cases hik : i = k
  · rw [hik]
    simp [mutate, h.diag k]
  · have hprod : B i k * B k i ≤ 0 := by
      rcases h i k with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; simp
      · nlinarith
      · nlinarith
    simp [mutate, hik, h.diag i, mutCoeff_eq_zero_of_mul_nonpos hprod]

theorem isSkewSymmetrizable_mutate {B : Matrix (ι) (ι) ℤ}
    (h : IsSkewSymmetrizable B) (k : ι) :
    IsSkewSymmetrizable (mutate B k) := by
  obtain ⟨d, hdpos, hd⟩ := h
  refine ⟨d, hdpos, ?_⟩
  intro i j
  have hdi : (0 : ℤ) < d i := by exact_mod_cast hdpos i
  have hdj : (0 : ℤ) < d j := by exact_mod_cast hdpos j
  have hdk : (0 : ℤ) < d k := by exact_mod_cast hdpos k
  by_cases hik : i = k
  · rw [hik]
    simp [mutate]
    have := hd k j
    linarith
  by_cases hjk : j = k
  · rw [hjk]
    simp [mutate]
    have := hd i k
    linarith
  simp only [mutate]
  rw [if_neg (by simp [hik, hjk]), if_neg (by simp [hik, hjk])]
  rw [mul_add, mul_add, hd i j]
  have hdik : (d i : ℤ) * B i k = - ((d k : ℤ) * B k i) := hd i k
  have hdjk : (d j : ℤ) * B j k = - ((d k : ℤ) * B k j) := hd j k
  have e1 : (d i : ℤ) * mutCoeff (B i k) (B k j) =
      (d k : ℤ) * mutCoeff (-(B k i)) (B k j) := by
    rw [← mutCoeff_mul_left (d i : ℤ) (B i k) (B k j) hdi, hdik]
    rw [show -((d k : ℤ) * B k i) = (d k : ℤ) * (-(B k i)) by ring]
    rw [mutCoeff_mul_left (d k : ℤ) (-(B k i)) (B k j) hdk]
  have e2 : (d j : ℤ) * mutCoeff (B j k) (B k i) =
      (d k : ℤ) * mutCoeff (-(B k j)) (B k i) := by
    rw [← mutCoeff_mul_left (d j : ℤ) (B j k) (B k i) hdj, hdjk]
    rw [show -((d k : ℤ) * B k j) = (d k : ℤ) * (-(B k j)) by ring]
    rw [mutCoeff_mul_left (d k : ℤ) (-(B k j)) (B k i) hdk]
  have e3 : mutCoeff (-(B k i)) (B k j) = - mutCoeff (-(B k j)) (B k i) :=
    mutCoeff_neg_swap (B k i) (B k j)
  rw [e1, e2, e3]
  ring

def cartanCounterpart (B : Matrix (ι) (ι) ℤ) : Matrix (ι) (ι) ℤ :=
  fun i j => if i = j then 2 else - |B i j|

@[simp] theorem cartanCounterpart_diag (B : Matrix (ι) (ι) ℤ) (i : ι) :
    cartanCounterpart B i i = 2 := by simp [cartanCounterpart]

theorem cartanCounterpart_offdiag (B : Matrix (ι) (ι) ℤ) {i j : ι}
    (h : i ≠ j) : cartanCounterpart B i j = - |B i j| := by
  simp [cartanCounterpart, h]

end Cluster

namespace Cluster

open Matrix

variable {n : ℕ}

structure Monomial (P : Type*) (n : ℕ) where
  
  coeff : P
  
  exps : Fin n → ℤ

namespace Monomial

variable {P : Type*} [CommGroup P]

@[ext] theorem ext {M N : Monomial P n} (h1 : M.coeff = N.coeff) (h2 : M.exps = N.exps) :
    M = N := by
  cases M; cases N; simp_all

instance : One (Monomial P n) := ⟨⟨1, 0⟩⟩
instance : Mul (Monomial P n) := ⟨fun M N => ⟨M.coeff * N.coeff, M.exps + N.exps⟩⟩
instance : Inv (Monomial P n) := ⟨fun M => ⟨M.coeff⁻¹, -M.exps⟩⟩

@[simp] theorem coeff_one : (1 : Monomial P n).coeff = 1 := rfl
@[simp] theorem exps_one : (1 : Monomial P n).exps = 0 := rfl
@[simp] theorem coeff_mul (M N : Monomial P n) : (M * N).coeff = M.coeff * N.coeff := rfl
@[simp] theorem exps_mul (M N : Monomial P n) : (M * N).exps = M.exps + N.exps := rfl
@[simp] theorem coeff_inv (M : Monomial P n) : M⁻¹.coeff = M.coeff⁻¹ := rfl
@[simp] theorem exps_inv (M : Monomial P n) : (M⁻¹).exps = -M.exps := rfl

instance : CommGroup (Monomial P n) where
  mul := (· * ·)
  one := 1
  inv := Inv.inv
  mul_assoc := by
    intro a b c
    apply Monomial.ext
    · simp [mul_assoc]
    · funext i; simp [add_assoc]
  one_mul := by
    intro a
    apply Monomial.ext
    · simp
    · funext i; simp
  mul_one := by
    intro a
    apply Monomial.ext
    · simp
    · funext i; simp
  inv_mul_cancel := by
    intro a
    apply Monomial.ext
    · simp
    · funext i; simp
  mul_comm := by
    intro a b
    apply Monomial.ext
    · simp [mul_comm]
    · funext i; simp [add_comm]

def expOf (M : Monomial P n) (i : Fin n) : ℤ := M.exps i

def Contains (i : Fin n) (M : Monomial P n) : Prop := 0 < M.exps i

def NotContains (i : Fin n) (M : Monomial P n) : Prop := ¬ Contains i M

end Monomial

structure ExchangePattern (V : Type*) (n : ℕ) (P : Type*) [CommGroup P] where
  
  adj : V → V → Prop
  
  adj_symm : ∀ ⦃t t'⦄, adj t t' → adj t' t
  
  label : V → V → Fin n
  
  B : V → Matrix (Fin n) (Fin n) ℤ
  
  B_sign : ∀ t, IsSignSkewSymmetric (B t)
  
  B_mut : ∀ ⦃t t'⦄, adj t t' → B t' = mutate (B t) (label t t')
  
  coeff : V → Fin n → P

variable {ι : Type*} [DecidableEq ι]

def mutateList (B : Matrix (ι) (ι) ℤ) (l : List (ι)) :
    Matrix (ι) (ι) ℤ :=
  l.foldl (fun B k => mutate B k) B

@[simp] theorem mutateList_nil (B : Matrix (ι) (ι) ℤ) : mutateList B [] = B := rfl

theorem mutateList_append (B : Matrix (ι) (ι) ℤ) (l₁ l₂ : List (ι)) :
    mutateList B (l₁ ++ l₂) = mutateList (mutateList B l₁) l₂ := by
  simp [mutateList, List.foldl_append]

theorem mutateList_cons (B : Matrix (ι) (ι) ℤ) (k : ι) (l : List (ι)) :
    mutateList B (k :: l) = mutateList (mutate B k) l := by
  simp [mutateList, List.foldl_cons]

theorem mutateList_double (B : Matrix (ι) (ι) ℤ) (k : ι) (l : List (ι)) :
    mutateList B (k :: k :: l) = mutateList B l := by
  rw [mutateList_cons, mutateList_cons, mutate_involutive]

theorem mutateList_backtrack (B : Matrix (ι) (ι) ℤ) (l₁ l₂ : List (ι))
    (k : ι) :
    mutateList B (l₁ ++ k :: k :: l₂) = mutateList B (l₁ ++ l₂) := by
  rw [mutateList_append, mutateList_append, mutateList_double]

def reduceWord : List (ι) → List (ι)
  | [] => []
  | [a] => [a]
  | a :: b :: l => if a = b then reduceWord l else a :: reduceWord (b :: l)

theorem mutateList_reduceWord (B : Matrix (ι) (ι) ℤ) (l : List (ι)) :
    mutateList B (reduceWord l) = mutateList B l := by
  have key : ∀ m, ∀ (B : Matrix (ι) (ι) ℤ), ∀ l : List (ι), l.length = m →
      mutateList B (reduceWord l) = mutateList B l := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro B l hl
      match l with
      | [] => simp [reduceWord]
      | [a] => simp [reduceWord]
      | a :: b :: l' =>
        rw [reduceWord]
        by_cases hab : a = b
        · rw [if_pos hab]
          have hl' : l'.length + 2 = m := by simpa using hl
          have hlt : l'.length < m := by omega
          rw [ih l'.length hlt B l' rfl]
          rw [← hab, mutateList_double]
        · rw [if_neg hab]
          have hl' : (b :: l').length + 1 = m := by simpa using hl
          have hlt : (b :: l').length < m := by omega
          rw [mutateList_cons, ih (b :: l').length hlt (mutate B a) (b :: l') rfl,
            ← mutateList_cons]
  exact key l.length B l rfl

theorem mutateList_wellDefined (B : Matrix (ι) (ι) ℤ) {l₁ l₂ : List (ι)}
    (h : reduceWord l₁ = reduceWord l₂) :
    mutateList B l₁ = mutateList B l₂ := by
  rw [← mutateList_reduceWord B l₁, ← mutateList_reduceWord B l₂, h]

end Cluster

namespace Cluster

open Matrix

variable {n : ℕ} {P : Type*} [CommGroup P]

def exchangeMonomial (B : Matrix (Fin n) (Fin n) ℤ) (p : P) (j : Fin n) :
    Monomial P n :=
  ⟨p, fun i => max (B i j) 0⟩

theorem exchangeMonomial_contains_iff (B : Matrix (Fin n) (Fin n) ℤ) (p : P) (j i : Fin n) :
    (exchangeMonomial B p j).Contains i ↔ 0 < B i j := by
  unfold Monomial.Contains exchangeMonomial
  simp

theorem exchangeMonomial_notContains_self {B : Matrix (Fin n) (Fin n) ℤ}
    (h : IsSignSkewSymmetric B) (p : P) (j : Fin n) :
    (exchangeMonomial B p j).NotContains j := by
  unfold Monomial.NotContains Monomial.Contains exchangeMonomial
  simp [h.diag j]

theorem exchangeMonomial_notContains_mutate {B : Matrix (Fin n) (Fin n) ℤ}
    (h : IsSignSkewSymmetric B) (p p' : P) {i j : Fin n}
    (hi : (exchangeMonomial B p j).Contains i) :
    (exchangeMonomial (mutate B j) p' j).NotContains i := by
  by_cases hij : i = j
  · subst hij
    exact absurd hi (exchangeMonomial_notContains_self h p i)
  rw [exchangeMonomial_contains_iff] at hi
  unfold Monomial.NotContains
  rw [exchangeMonomial_contains_iff]
  
  have hmut : mutate B j i j = - B i j := by
    simp [mutate]
  rw [hmut]
  omega

theorem exchangeMonomial_contains_swap {B : Matrix (Fin n) (Fin n) ℤ}
    (h : IsSignSkewSymmetric B) (p₁ p₂ : P) {i j : Fin n} (hij : i ≠ j) :
    (exchangeMonomial B p₁ i).Contains j ↔
      (exchangeMonomial (mutate B i) p₂ j).Contains i := by
  
  have hmut : mutate B i i j = - B i j := by
    simp [mutate]
  rw [exchangeMonomial_contains_iff, exchangeMonomial_contains_iff, hmut]
  
  rcases h i j with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]; simp
  · constructor
    · intro hji; omega
    · intro hij'; omega
  · constructor
    · intro hji; omega
    · intro hij'; omega

end Cluster

namespace Cluster

open Matrix

variable {n : ℕ} {P : Type*} [CommGroup P]

noncomputable def substMono (M₀ : Monomial P n) (j : Fin n) (M : Monomial P n) :
    Monomial P n :=
  ⟨M.coeff * M₀.coeff ^ M.exps j,
   fun k => if k = j then - M.exps j + M.exps j * M₀.exps j
            else M.exps k + M.exps j * M₀.exps k⟩

@[simp] theorem substMono_coeff (M₀ : Monomial P n) (j : Fin n) (M : Monomial P n) :
    (substMono M₀ j M).coeff = M.coeff * M₀.coeff ^ M.exps j := rfl

@[simp] theorem substMono_exps_self (M₀ : Monomial P n) (j : Fin n) (M : Monomial P n) :
    (substMono M₀ j M).exps j = - M.exps j + M.exps j * M₀.exps j := by
  simp [substMono]

theorem substMono_exps_of_ne (M₀ : Monomial P n) {j k : Fin n} (h : k ≠ j)
    (M : Monomial P n) :
    (substMono M₀ j M).exps k = M.exps k + M.exps j * M₀.exps k := by
  simp [substMono, h]

theorem substMono_mul (M₀ : Monomial P n) (j : Fin n) (M N : Monomial P n) :
    substMono M₀ j (M * N) = substMono M₀ j M * substMono M₀ j N := by
  apply Monomial.ext
  · simp only [substMono_coeff, Monomial.coeff_mul, Monomial.exps_mul]
    rw [Pi.add_apply, _root_.zpow_add]
    ac_rfl
  · funext k
    by_cases hk : k = j
    · subst hk
      simp only [substMono_exps_self, Monomial.exps_mul, Pi.add_apply]
      ring
    · simp only [substMono_exps_of_ne M₀ hk, Monomial.exps_mul, Pi.add_apply]
      ring

noncomputable def m0Mono (B : Matrix (Fin n) (Fin n) ℤ) (q₂ q₃ : P)
    (i j : Fin n) : Monomial P n :=
  let B₂ := mutate B i
  let B₃ := mutate B₂ j
  if 0 < B₂ i j then exchangeMonomial B₃ q₃ j
  else if 0 < B₃ i j then exchangeMonomial B₂ q₂ j
  else 1

noncomputable def axiom27At (B : Matrix (Fin n) (Fin n) ℤ)
    (p₁ p₂ p₃ p₄ q₂ q₃ : P) (i j : Fin n) : Prop :=
  let B₂ := mutate B i
  let B₃ := mutate B₂ j
  let B₄ := mutate B₃ i
  exchangeMonomial B₃ p₃ i * (exchangeMonomial B₄ p₄ i)⁻¹ =
    substMono (m0Mono B q₂ q₃ i j) j
      (exchangeMonomial B₂ p₂ i * (exchangeMonomial B p₁ i)⁻¹)

noncomputable def coeffRelationAt (B : Matrix (Fin n) (Fin n) ℤ)
    (p₁ p₂ p₃ p₄ q₂ q₃ : P) (i j : Fin n) : Prop :=
  let B₂ := mutate B i
  let B₃ := mutate B₂ j
  p₁ * p₃ * q₃ ^ (max (B₃ j i) 0) = p₂ * p₄ * q₂ ^ (max (B₂ j i) 0)

variable {ι : Type*} [DecidableEq ι]

theorem mutate_apply_col {B : Matrix ι ι ℤ} {k a : ι} :
    mutate B k a k = - B a k := by
  simp [mutate]

theorem mutate_apply_row {B : Matrix ι ι ℤ} {k a : ι} :
    mutate B k k a = - B k a := by
  simp [mutate]

theorem mutate_apply_of_ne {B : Matrix ι ι ℤ} {k a b : ι} (ha : a ≠ k) (hb : b ≠ k) :
    mutate B k a b = B a b + mutCoeff (B a k) (B k b) := by
  simp [mutate, ha, hb]

theorem max_sub_max_neg (x : ℤ) : max x 0 - max (-x) 0 = x := by
  by_cases h : 0 ≤ x
  · rw [max_eq_left h, max_eq_right (by omega)]; omega
  · rw [max_eq_right (by omega), max_eq_left (by omega)]; omega

theorem max_neg_add_neg_max (x : ℤ) : max (-x) 0 + - max x 0 = -x := by
  have h := max_sub_max_neg x
  linarith

theorem mutCoeff_eq_mul_max_of_right_nonpos (x y : ℤ) (hy : y ≤ 0) :
    mutCoeff x y = y * max (-x) 0 := by
  simp only [mutCoeff]
  rw [max_eq_right hy, max_eq_left (by omega : 0 ≤ -y)]
  ring

theorem mutCoeff_eq_mul_max_of_right_nonneg (x y : ℤ) (hy : 0 ≤ y) :
    mutCoeff x y = y * max x 0 := by
  simp only [mutCoeff]
  rw [max_eq_left hy, max_eq_right (by omega : -y ≤ 0)]
  ring

theorem mutate_mutate_apply_col' (B : Matrix (Fin n) (Fin n) ℤ) {i j k : Fin n}
    (hij : i ≠ j) (hk : k ≠ j) :
    mutate (mutate B i) j k i =
      - B k i + mutCoeff (mutate B i k j) (mutate B i j i) := by
  rw [mutate_apply_of_ne hk hij, mutate_apply_col (B := B) (k := i) (a := k),
    mutate_apply_col (B := B) (k := i) (a := j)]

theorem axiom27_trivial (B : Matrix (Fin n) (Fin n) ℤ) (hB : IsSignSkewSymmetric B)
    (i j : Fin n) (hij : i ≠ j) :
    axiom27At (P := P) B 1 1 1 1 1 1 i j := by
  unfold axiom27At m0Mono
  apply Monomial.ext
  · simp only [Monomial.coeff_mul, Monomial.coeff_inv, substMono_coeff, exchangeMonomial]
    split_ifs with hA hB3 <;> simp
  · funext k
    by_cases hk : k = j
    · subst hk
      simp only [substMono_exps_self, exchangeMonomial, Monomial.exps_mul,
        Monomial.exps_inv, Pi.add_apply, Pi.inv_apply, Pi.neg_apply, Pi.one_apply]
      split_ifs with hA hB3
      · simp [mutate_apply_col, mutate_apply_row, mutate_diag hB, neg_neg, neg_zero,
          max_self, Monomial.exps_one]
        try ring
      · simp [mutate_apply_col, mutate_apply_row, mutate_diag hB, neg_neg, neg_zero,
          max_self, Monomial.exps_one]
        try ring
      · simp [mutate_apply_col, mutate_apply_row, mutate_diag hB, neg_neg, neg_zero,
          max_self, Monomial.exps_one]
        try ring
    · simp only [substMono_exps_of_ne _ hk, exchangeMonomial, Monomial.exps_mul,
        Monomial.exps_inv, Pi.add_apply, Pi.inv_apply, Pi.neg_apply, Pi.one_apply]
      split_ifs with hA hB3
      · 
        simp only [exchangeMonomial]
        have hBi : B i j < 0 := by
          have := hA; rw [show mutate B i i j = - B i j by rw [mutate_apply_row]] at this; omega
        have hy : mutate B i j i ≤ 0 := by
          rw [mutate_apply_col]
          rcases hB i j with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> omega
        have hL : max (mutate (mutate B i) j k i) 0 +
            - max (mutate (mutate (mutate B i) j) i k i) 0 =
            mutate (mutate B i) j k i := by
          rw [mutate_apply_col (B := mutate (mutate B i) j) (k := i) (a := k)]
          linarith [max_sub_max_neg (mutate (mutate B i) j k i)]
        have hki : mutate B i k i = - B k i := mutate_apply_col
        have hji : mutate B i j i = - B j i := mutate_apply_col
        have hkj : mutate (mutate B i) j k j = - mutate B i k j := mutate_apply_col
        have h3 : mutate (mutate B i) j k i =
            - B k i + mutCoeff (mutate B i k j) (mutate B i j i) :=
          mutate_mutate_apply_col' B hij hk
        rw [hL, hki, hji, h3]
        rw [max_neg_add_neg_max, max_neg_add_neg_max]
        rw [hkj]
        rw [mutCoeff_eq_mul_max_of_right_nonpos _ _ hy]
        rw [hji]
      · 
        simp only [exchangeMonomial]
        have hBi : 0 < B i j := by
          have := hB3
          rw [show mutate (mutate B i) j i j = B i j by
            rw [mutate_apply_col, mutate_apply_row]; ring] at this
          exact this
        have hy : 0 ≤ mutate B i j i := by
          rw [mutate_apply_col]
          rcases hB i j with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> omega
        have hL : max (mutate (mutate B i) j k i) 0 +
            - max (mutate (mutate (mutate B i) j) i k i) 0 =
            mutate (mutate B i) j k i := by
          rw [mutate_apply_col (B := mutate (mutate B i) j) (k := i) (a := k)]
          linarith [max_sub_max_neg (mutate (mutate B i) j k i)]
        have hki : mutate B i k i = - B k i := mutate_apply_col
        have hji : mutate B i j i = - B j i := mutate_apply_col
        have h3 : mutate (mutate B i) j k i =
            - B k i + mutCoeff (mutate B i k j) (mutate B i j i) :=
          mutate_mutate_apply_col' B hij hk
        rw [hL, hki, hji, h3]
        rw [max_neg_add_neg_max, max_neg_add_neg_max]
        rw [mutCoeff_eq_mul_max_of_right_nonneg _ _ hy]
        rw [hji]
      · 
        have hBi0 : B i j = 0 := by
          have h1 := hA
          rw [show mutate B i i j = - B i j by rw [mutate_apply_row]] at h1
          have h2 := hB3
          rw [show mutate (mutate B i) j i j = B i j by
            rw [mutate_apply_col, mutate_apply_row]; ring] at h2
          omega
        have hy : mutate B i j i = 0 := by
          rw [mutate_apply_col]
          rcases hB i j with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> omega
        have hL : max (mutate (mutate B i) j k i) 0 +
            - max (mutate (mutate (mutate B i) j) i k i) 0 =
            mutate (mutate B i) j k i := by
          rw [mutate_apply_col (B := mutate (mutate B i) j) (k := i) (a := k)]
          linarith [max_sub_max_neg (mutate (mutate B i) j k i)]
        have hki : mutate B i k i = - B k i := mutate_apply_col
        have h3 : mutate (mutate B i) j k i =
            - B k i + mutCoeff (mutate B i k j) (mutate B i j i) :=
          mutate_mutate_apply_col' B hij hk
        rw [hL, hki, h3, hy]
        rw [mutCoeff_zero_right]
        rw [show max (0:ℤ) 0 = 0 by simp]
        rw [show (1 : Monomial P n).exps k = 0 by simp [Monomial.exps_one]]
        have hm := max_sub_max_neg (B k i)
        linarith

theorem axiom27_exps (B : Matrix (Fin n) (Fin n) ℤ) (hB : IsSignSkewSymmetric B)
    (i j : Fin n) (hij : i ≠ j) (p₁ p₂ p₃ p₄ q₂ q₃ : P) :
    (exchangeMonomial (mutate (mutate B i) j) p₃ i *
        (exchangeMonomial (mutate (mutate (mutate B i) j) i) p₄ i)⁻¹).exps =
      (substMono (m0Mono B q₂ q₃ i j) j
        (exchangeMonomial (mutate B i) p₂ i *
          (exchangeMonomial B p₁ i)⁻¹)).exps := by
  unfold m0Mono
  funext k
  by_cases hk : k = j
  · subst hk
    simp only [substMono_exps_self, exchangeMonomial, Monomial.exps_mul,
      Monomial.exps_inv, Pi.add_apply, Pi.inv_apply, Pi.neg_apply, Pi.one_apply]
    split_ifs with hA hB3
    · simp [mutate_apply_col, mutate_apply_row, mutate_diag hB, neg_neg, neg_zero,
        max_self, Monomial.exps_one]
      try ring
    · simp [mutate_apply_col, mutate_apply_row, mutate_diag hB, neg_neg, neg_zero,
        max_self, Monomial.exps_one]
      try ring
    · simp [mutate_apply_col, mutate_apply_row, mutate_diag hB, neg_neg, neg_zero,
        max_self, Monomial.exps_one]
      try ring
  · simp only [substMono_exps_of_ne _ hk, exchangeMonomial, Monomial.exps_mul,
      Monomial.exps_inv, Pi.add_apply, Pi.inv_apply, Pi.neg_apply, Pi.one_apply]
    split_ifs with hA hB3
    · 
      simp only [exchangeMonomial]
      have hBi : B i j < 0 := by
        have := hA; rw [show mutate B i i j = - B i j by rw [mutate_apply_row]] at this; omega
      have hy : mutate B i j i ≤ 0 := by
        rw [mutate_apply_col]
        rcases hB i j with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> omega
      have hL : max (mutate (mutate B i) j k i) 0 +
          - max (mutate (mutate (mutate B i) j) i k i) 0 =
          mutate (mutate B i) j k i := by
        rw [mutate_apply_col (B := mutate (mutate B i) j) (k := i) (a := k)]
        linarith [max_sub_max_neg (mutate (mutate B i) j k i)]
      have hki : mutate B i k i = - B k i := mutate_apply_col
      have hji : mutate B i j i = - B j i := mutate_apply_col
      have hkj : mutate (mutate B i) j k j = - mutate B i k j := mutate_apply_col
      have h3 : mutate (mutate B i) j k i =
          - B k i + mutCoeff (mutate B i k j) (mutate B i j i) :=
        mutate_mutate_apply_col' B hij hk
      rw [hL, hki, hji, h3]
      rw [max_neg_add_neg_max, max_neg_add_neg_max]
      rw [hkj]
      rw [mutCoeff_eq_mul_max_of_right_nonpos _ _ hy]
      rw [hji]
    · 
      simp only [exchangeMonomial]
      have hBi : 0 < B i j := by
        have := hB3
        rw [show mutate (mutate B i) j i j = B i j by
          rw [mutate_apply_col, mutate_apply_row]; ring] at this
        exact this
      have hy : 0 ≤ mutate B i j i := by
        rw [mutate_apply_col]
        rcases hB i j with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> omega
      have hL : max (mutate (mutate B i) j k i) 0 +
          - max (mutate (mutate (mutate B i) j) i k i) 0 =
          mutate (mutate B i) j k i := by
        rw [mutate_apply_col (B := mutate (mutate B i) j) (k := i) (a := k)]
        linarith [max_sub_max_neg (mutate (mutate B i) j k i)]
      have hki : mutate B i k i = - B k i := mutate_apply_col
      have hji : mutate B i j i = - B j i := mutate_apply_col
      have h3 : mutate (mutate B i) j k i =
          - B k i + mutCoeff (mutate B i k j) (mutate B i j i) :=
        mutate_mutate_apply_col' B hij hk
      rw [hL, hki, hji, h3]
      rw [max_neg_add_neg_max, max_neg_add_neg_max]
      rw [mutCoeff_eq_mul_max_of_right_nonneg _ _ hy]
      rw [hji]
    · 
      have hBi0 : B i j = 0 := by
        have h1 := hA
        rw [show mutate B i i j = - B i j by rw [mutate_apply_row]] at h1
        have h2 := hB3
        rw [show mutate (mutate B i) j i j = B i j by
          rw [mutate_apply_col, mutate_apply_row]; ring] at h2
        omega
      have hy : mutate B i j i = 0 := by
        rw [mutate_apply_col]
        rcases hB i j with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> omega
      have hL : max (mutate (mutate B i) j k i) 0 +
          - max (mutate (mutate (mutate B i) j) i k i) 0 =
          mutate (mutate B i) j k i := by
        rw [mutate_apply_col (B := mutate (mutate B i) j) (k := i) (a := k)]
        linarith [max_sub_max_neg (mutate (mutate B i) j k i)]
      have hki : mutate B i k i = - B k i := mutate_apply_col
      have h3 : mutate (mutate B i) j k i =
          - B k i + mutCoeff (mutate B i k j) (mutate B i j i) :=
        mutate_mutate_apply_col' B hij hk
      rw [hL, hki, h3, hy]
      rw [mutCoeff_zero_right]
      rw [show max (0:ℤ) 0 = 0 by simp]
      rw [show (1 : Monomial P n).exps k = 0 by simp [Monomial.exps_one]]
      have hm := max_sub_max_neg (B k i)
      linarith

theorem mul_inv_cancel_comm (a b : P) : a * b * a⁻¹ = b := by
  rw [mul_comm a b, mul_inv_cancel_right]

theorem mul_inv_cancel_comm' (a b : P) : a * (b * a⁻¹) = b := by
  rw [← mul_assoc, mul_inv_cancel_comm]

theorem inv_mul_cancel_comm (a b : P) : a⁻¹ * b * a = b := by
  rw [mul_comm a⁻¹ b, inv_mul_cancel_right]

theorem inv_mul_cancel_comm' (a b : P) : a⁻¹ * (b * a) = b := by
  rw [← mul_assoc, inv_mul_cancel_comm]

theorem max_neg_sub_max (x : ℤ) : max (-x) 0 - max x 0 = -x := by
  linarith [max_sub_max_neg x]

theorem coeff_group_iff (p₁ p₂ p₃ p₄ q : P) (n : ℤ) :
    (p₃ * p₄⁻¹ = p₂ * p₁⁻¹ * (q ^ n)⁻¹) ↔ (p₁ * p₃ * q ^ n = p₂ * p₄) := by
  constructor
  · intro h
    have h2 := congrArg (fun x => x * (p₄ * q ^ n * p₁)) h
    calc p₁ * p₃ * q ^ n
        = (p₃ * p₄⁻¹) * (p₄ * q ^ n * p₁) := by
          simp only [mul_assoc, mul_comm, mul_left_comm, mul_inv_cancel_comm,
            mul_inv_cancel_comm', inv_mul_cancel_comm, inv_mul_cancel_comm',
            one_mul, mul_one]
      _ = (p₂ * p₁⁻¹ * (q ^ n)⁻¹) * (p₄ * q ^ n * p₁) := h2
      _ = p₂ * p₄ := by
          simp only [mul_assoc, mul_comm, mul_left_comm, mul_inv_cancel_comm,
            mul_inv_cancel_comm', inv_mul_cancel_comm, inv_mul_cancel_comm',
            one_mul, mul_one]
  · intro h
    apply (mul_right_cancel_iff (a := q ^ n * p₄ * p₁)).mp
    simpa [mul_assoc, mul_comm, mul_left_comm] using h

theorem coeff_of_coeffRelation (B : Matrix (Fin n) (Fin n) ℤ) (hB : IsSignSkewSymmetric B)
    (i j : Fin n) (hij : i ≠ j) (p₁ p₂ p₃ p₄ q₂ q₃ : P)
    (hrel : coeffRelationAt B p₁ p₂ p₃ p₄ q₂ q₃ i j) :
    (exchangeMonomial (mutate (mutate B i) j) p₃ i *
        (exchangeMonomial (mutate (mutate (mutate B i) j) i) p₄ i)⁻¹).coeff =
      (substMono (m0Mono B q₂ q₃ i j) j
        (exchangeMonomial (mutate B i) p₂ i *
          (exchangeMonomial B p₁ i)⁻¹)).coeff := by
  unfold coeffRelationAt at hrel
  unfold m0Mono
  simp only [exchangeMonomial, substMono, Monomial.coeff_mul, Monomial.coeff_inv,
    Monomial.exps_mul, Monomial.exps_inv, Pi.add_apply, Pi.inv_apply]
  split_ifs with hA hB3
  · 
    have hBi : B i j < 0 := by
      have := hA
      rw [show mutate B i i j = - B i j by rw [mutate_apply_row]] at this
      omega
    have hBj : 0 < B j i := by
      rcases hB i j with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> omega
    have hB2ji : mutate B i j i = - B j i := mutate_apply_col
    have hB3ji : mutate (mutate B i) j j i = B j i := by
      rw [mutate_apply_row (B := mutate B i) (k := j) (a := i), hB2ji]; ring
    have hmax2 : max (mutate B i j i) 0 = 0 := by rw [hB2ji]; exact max_eq_right (by omega)
    have hmax3 : max (mutate (mutate B i) j j i) 0 = B j i := by rw [hB3ji]; exact max_eq_left (by omega)
    simp only [hmax2, hmax3] at hrel
    rw [zpow_zero] at hrel
    simp only [mul_one] at hrel
    have hcoeff := (coeff_group_iff p₁ p₂ p₃ p₄ q₃ (B j i)).mpr hrel
    
    have hExp : max (mutate B i j i) 0 + - max (B j i) 0 = - B j i := by
      rw [hB2ji, max_neg_add_neg_max]
    simp only [Pi.neg_apply] at ⊢
    rw [hExp, _root_.zpow_neg]
    exact hcoeff
  · 
    have hBi : 0 < B i j := by
      have := hB3
      rw [show mutate (mutate B i) j i j = B i j by
        rw [mutate_apply_col (B := mutate B i) (k := j) (a := i),
          mutate_apply_row (B := B) (k := i) (a := j)]; ring] at this
      exact this
    have hBj : B j i < 0 := by
      rcases hB i j with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> omega
    have hB2ji : mutate B i j i = - B j i := mutate_apply_col
    have hB3ji : mutate (mutate B i) j j i = B j i := by
      rw [mutate_apply_row (B := mutate B i) (k := j) (a := i), hB2ji]; ring
    have hmax2 : max (mutate B i j i) 0 = - B j i := by rw [hB2ji]; exact max_eq_left (by omega)
    have hmax3 : max (mutate (mutate B i) j j i) 0 = 0 := by rw [hB3ji]; exact max_eq_right (by omega)
    simp only [hmax2, hmax3] at hrel
    rw [zpow_zero] at hrel
    simp only [mul_one] at hrel
    have hH : p₁ * p₃ * q₂ ^ (B j i) = p₂ * p₄ := by
      have h3 := hrel
      rw [_root_.zpow_neg] at h3
      have := congrArg (fun x => x * q₂ ^ (B j i)) h3
      simpa [mul_assoc, mul_comm, mul_left_comm] using this
    have hcoeff := (coeff_group_iff p₁ p₂ p₃ p₄ q₂ (B j i)).mpr hH
    have hExp : max (mutate B i j i) 0 + - max (B j i) 0 = - B j i := by
      rw [hB2ji, max_neg_add_neg_max]
    simp only [Pi.neg_apply] at ⊢
    rw [hExp, _root_.zpow_neg]
    exact hcoeff
  · 
    have hBi0 : B i j = 0 := by
      have h1 := hA
      rw [show mutate B i i j = - B i j by rw [mutate_apply_row]] at h1
      have h2 := hB3
      rw [show mutate (mutate B i) j i j = B i j by
        rw [mutate_apply_col (B := mutate B i) (k := j) (a := i),
          mutate_apply_row (B := B) (k := i) (a := j)]; ring] at h2
      omega
    have hBj0 : B j i = 0 := by
      rcases hB i j with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> omega
    have hB2ji : mutate B i j i = - B j i := mutate_apply_col
    have hmax2 : max (mutate B i j i) 0 = 0 := by rw [hB2ji, hBj0]; simp
    have hmax : max (mutate (mutate B i) j j i) 0 = 0 := by
      have hB3ji : mutate (mutate B i) j j i = B j i := by
        rw [mutate_apply_row (B := mutate B i) (k := j) (a := i), hB2ji]; ring
      rw [hB3ji, hBj0]; simp
    simp only [hmax2, hmax] at hrel
    simp only [zpow_zero, mul_one] at hrel
    have hcoeff := (coeff_group_iff p₁ p₂ p₃ p₄ 1 0).mpr (by simpa using hrel)
    have hExp : max (mutate B i j i) 0 + - max (B j i) 0 = 0 := by
      rw [hB2ji, hBj0]; simp
    simp only [Pi.neg_apply, Monomial.coeff_one] at ⊢
    rw [hExp, zpow_zero, mul_one]
    simpa using hcoeff

theorem axiom27_of_coeffRelation (B : Matrix (Fin n) (Fin n) ℤ)
    (hB : IsSignSkewSymmetric B) (i j : Fin n) (hij : i ≠ j)
    (p₁ p₂ p₃ p₄ q₂ q₃ : P)
    (hrel : coeffRelationAt B p₁ p₂ p₃ p₄ q₂ q₃ i j) :
    axiom27At B p₁ p₂ p₃ p₄ q₂ q₃ i j := by
  unfold axiom27At
  apply Monomial.ext
  · exact coeff_of_coeffRelation B hB i j hij p₁ p₂ p₃ p₄ q₂ q₃ hrel
  · exact axiom27_exps B hB i j hij p₁ p₂ p₃ p₄ q₂ q₃

theorem coeffRelation_of_axiom27 (B : Matrix (Fin n) (Fin n) ℤ)
    (hB : IsSignSkewSymmetric B) (i j : Fin n) (hij : i ≠ j)
    (p₁ p₂ p₃ p₄ q₂ q₃ : P)
    (h : axiom27At B p₁ p₂ p₃ p₄ q₂ q₃ i j) :
    coeffRelationAt B p₁ p₂ p₃ p₄ q₂ q₃ i j := by
  unfold coeffRelationAt
  change p₁ * p₃ * q₃ ^ max (mutate (mutate B i) j j i) 0 =
    p₂ * p₄ * q₂ ^ max (mutate B i j i) 0
  unfold axiom27At at h
  have hcoeff := congrArg Monomial.coeff h
  unfold m0Mono at hcoeff
  simp only [exchangeMonomial, substMono, Monomial.coeff_mul, Monomial.coeff_inv,
    Monomial.exps_mul, Monomial.exps_inv, Pi.add_apply, Pi.inv_apply] at hcoeff
  split_ifs at hcoeff with hA hB3
  · 
    have hBi : B i j < 0 := by
      have := hA
      rw [show mutate B i i j = - B i j by rw [mutate_apply_row]] at this
      omega
    have hBj : 0 < B j i := by
      rcases hB i j with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> omega
    have hB2ji : mutate B i j i = - B j i := mutate_apply_col
    have hB3ji : mutate (mutate B i) j j i = B j i := by
      rw [mutate_apply_row (B := mutate B i) (k := j) (a := i), hB2ji]; ring
    have hmax2 : max (mutate B i j i) 0 = 0 := by rw [hB2ji]; exact max_eq_right (by omega)
    have hmax3 : max (mutate (mutate B i) j j i) 0 = B j i := by rw [hB3ji]; exact max_eq_left (by omega)
    rw [hmax2, hmax3, zpow_zero, mul_one]
    have hExp : max (mutate B i j i) 0 + - max (B j i) 0 = - B j i := by
      rw [hB2ji, max_neg_add_neg_max]
    simp only [Pi.neg_apply] at hcoeff ⊢
    rw [hExp, _root_.zpow_neg] at hcoeff
    have hH := (coeff_group_iff p₁ p₂ p₃ p₄ q₃ (B j i)).mp hcoeff
    simpa using hH
  · 
    have hBi : 0 < B i j := by
      have := hB3
      rw [show mutate (mutate B i) j i j = B i j by
        rw [mutate_apply_col (B := mutate B i) (k := j) (a := i),
          mutate_apply_row (B := B) (k := i) (a := j)]; ring] at this
      exact this
    have hBj : B j i < 0 := by
      rcases hB i j with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> omega
    have hB2ji : mutate B i j i = - B j i := mutate_apply_col
    have hB3ji : mutate (mutate B i) j j i = B j i := by
      rw [mutate_apply_row (B := mutate B i) (k := j) (a := i), hB2ji]; ring
    have hmax2 : max (mutate B i j i) 0 = - B j i := by rw [hB2ji]; exact max_eq_left (by omega)
    have hmax3 : max (mutate (mutate B i) j j i) 0 = 0 := by rw [hB3ji]; exact max_eq_right (by omega)
    rw [hmax2, hmax3, zpow_zero, mul_one]
    have hExp : max (mutate B i j i) 0 + - max (B j i) 0 = - B j i := by
      rw [hB2ji, max_neg_add_neg_max]
    simp only [Pi.neg_apply] at hcoeff ⊢
    rw [hExp, _root_.zpow_neg] at hcoeff
    have hH := (coeff_group_iff p₁ p₂ p₃ p₄ q₂ (B j i)).mp hcoeff
    
    have := congrArg (fun x => x * (q₂ ^ (B j i))⁻¹) hH
    simpa [mul_assoc, mul_comm, mul_left_comm] using this
  · 
    have hBi0 : B i j = 0 := by
      have h1 := hA
      rw [show mutate B i i j = - B i j by rw [mutate_apply_row]] at h1
      have h2 := hB3
      rw [show mutate (mutate B i) j i j = B i j by
        rw [mutate_apply_col (B := mutate B i) (k := j) (a := i),
          mutate_apply_row (B := B) (k := i) (a := j)]; ring] at h2
      omega
    have hBj0 : B j i = 0 := by
      rcases hB i j with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> omega
    have hB2ji : mutate B i j i = - B j i := mutate_apply_col
    have hmax2 : max (mutate B i j i) 0 = 0 := by rw [hB2ji, hBj0]; simp
    have hmax : max (mutate (mutate B i) j j i) 0 = 0 := by
      have hB3ji : mutate (mutate B i) j j i = B j i := by
        rw [mutate_apply_row (B := mutate B i) (k := j) (a := i), hB2ji]; ring
      rw [hB3ji, hBj0]; simp
    rw [hmax2, hmax]
    simp only [Pi.neg_apply, zpow_zero, mul_one] at hcoeff ⊢
    have hExp : max (mutate B i j i) 0 + - max (B j i) 0 = 0 := by
      rw [hB2ji, hBj0]; simp
    rw [hExp, zpow_zero, mul_one] at hcoeff
    have hH := (coeff_group_iff p₁ p₂ p₃ p₄ 1 0).mp (by simpa using hcoeff)
    simpa [zpow_zero] using hH

theorem proposition_5_1 (B : Matrix (Fin n) (Fin n) ℤ)
    (hB : IsSignSkewSymmetric B) (i j : Fin n) (hij : i ≠ j)
    (p₁ p₂ p₃ p₄ q₂ q₃ : P) :
    axiom27At B p₁ p₂ p₃ p₄ q₂ q₃ i j ↔
      coeffRelationAt B p₁ p₂ p₃ p₄ q₂ q₃ i j :=
  ⟨coeffRelation_of_axiom27 B hB i j hij p₁ p₂ p₃ p₄ q₂ q₃,
    axiom27_of_coeffRelation B hB i j hij p₁ p₂ p₃ p₄ q₂ q₃⟩
end Cluster

namespace Cluster

open Matrix

def bwB : Matrix (Fin 3) (Fin 3) ℤ :=
  !![0, 1, 1; -1, 0, 1; -1, -1, 0]

def bwM1 : Matrix (Fin 3) (Fin 3) ℤ :=
  !![0, -1, -1; 1, 0, 1; 1, -1, 0]

def bwM2 : Matrix (Fin 3) (Fin 3) ℤ :=
  !![0, -2, 1; 2, 0, -1; -1, 1, 0]

theorem bwB_skew : bwBᵀ = -bwB := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [bwB]

theorem bwB_isSignSkewSymmetric : IsSignSkewSymmetric bwB := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [bwB]

theorem bwB_mutate_one : mutate bwB 0 = bwM1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mutate, bwB, bwM1, mutCoeff]

theorem bwM1_mutate_three : mutate bwM1 2 = bwM2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mutate, bwM1, bwM2, mutCoeff]

theorem bwM1_skew : bwM1ᵀ = -bwM1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [bwM1]

theorem bwM2_skew : bwM2ᵀ = -bwM2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [bwM2]

def bwW : Fin 3 → ℤ := ![0, 1, 0]

def bwZ : Fin 3 → ℤ := ![1, 0, 1]

noncomputable def bwDelta (m : ℤ) : Fin 3 → ℤ :=
  if m = 1 then ![-1, 0, 0]
  else if m = 2 then ![0, -1, 0]
  else if m = 3 then ![0, 0, -1]
  else if m % 2 = 0 then
    if m = 0 then ![0, 0, 1]
    else if 0 < m then
      let k := (m - 4) / 2
      ![k + 1, k, k]
    else
      let k := (-m) / 2
      ![k, k, k + 1]
  else
    if m < 1 then
      let k := (1 - m) / 2
      ![k - 1, k, k]
    else
      let k := (m - 3) / 2
      ![k, k, k - 1]

theorem bwDelta_samples :
    bwDelta (-4) = ![2, 2, 3] ∧ bwDelta (-3) = ![1, 2, 2] ∧
    bwDelta (-2) = ![1, 1, 2] ∧ bwDelta (-1) = ![0, 1, 1] ∧
    bwDelta 0 = ![0, 0, 1] ∧ bwDelta 1 = ![-1, 0, 0] ∧
    bwDelta 2 = ![0, -1, 0] ∧ bwDelta 3 = ![0, 0, -1] ∧
    bwDelta 4 = ![1, 0, 0] ∧ bwDelta 5 = ![1, 1, 0] ∧
    bwDelta 6 = ![2, 1, 1] ∧ bwDelta 7 = ![2, 2, 1] ∧
    bwDelta 8 = ![3, 2, 2] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem bwDelta_odd_low (m : ℕ) :
    bwDelta (1 - 2*(m:ℤ)) = ![ (m:ℤ) - 1, (m:ℤ), (m:ℤ) ] := by
  rcases m with _ | m
  · simp [bwDelta]
  · push_cast
    have h1 : (1 - 2*((m:ℤ)+1)) ≠ 1 := by omega
    have h2 : (1 - 2*((m:ℤ)+1)) ≠ 2 := by omega
    have h3 : (1 - 2*((m:ℤ)+1)) ≠ 3 := by omega
    have hodd : (1 - 2*((m:ℤ)+1)) % 2 ≠ 0 := by omega
    have hlt : (1 - 2*((m:ℤ)+1)) < 1 := by omega
    simp only [bwDelta, h1, h2, h3, hodd, if_false, hlt]
    have hk : (1 - (1 - 2*((m:ℤ)+1))) / 2 = ((m:ℤ)+1) := by omega
    rw [hk]
    try simp

theorem bwDelta_odd_high (m : ℕ) :
    bwDelta (2*(m:ℤ) + 3) = ![ (m:ℤ), (m:ℤ), (m:ℤ) - 1 ] := by
  rcases m with _ | m
  · simp [bwDelta]
  · push_cast
    have h1 : 2*((m:ℤ)+1)+3 ≠ 1 := by omega
    have h2 : 2*((m:ℤ)+1)+3 ≠ 2 := by omega
    have h3 : 2*((m:ℤ)+1)+3 ≠ 3 := by omega
    have hodd : (2*((m:ℤ)+1)+3) % 2 ≠ 0 := by omega
    have hlt : ¬ (2*((m:ℤ)+1)+3) < 1 := by omega
    simp only [bwDelta, h1, h2, h3, hodd, if_false, hlt]
    have hk : (2*((m:ℤ)+1)+3 - 3) / 2 = (m:ℤ)+1 := by omega
    rw [hk]
    try simp

theorem bwDelta_even_low (m : ℕ) :
    bwDelta (-(2*(m:ℤ))) = ![ (m:ℤ), (m:ℤ), (m:ℤ) + 1 ] := by
  rcases m with _ | m
  · simp [bwDelta]
  · push_cast
    have h1 : (-(2*((m:ℤ)+1))) ≠ 1 := by omega
    have h2 : (-(2*((m:ℤ)+1))) ≠ 2 := by omega
    have h3 : (-(2*((m:ℤ)+1))) ≠ 3 := by omega
    have heven : (-(2*((m:ℤ)+1))) % 2 = 0 := by omega
    have hne0 : (-(2*((m:ℤ)+1))) ≠ 0 := by omega
    have hnpos : ¬ 0 < (-(2*((m:ℤ)+1))) := by omega
    simp only [bwDelta, h1, h2, h3, heven, if_true, if_false, hne0, hnpos]
    have hk : (-(-(2*((m:ℤ)+1)))) / 2 = ((m:ℤ)+1) := by omega
    rw [hk]
    try simp

theorem bwDelta_even_high (m : ℕ) :
    bwDelta (2*(m:ℤ) + 4) = ![ (m:ℤ) + 1, (m:ℤ), (m:ℤ) ] := by
  have h1 : (2*(m:ℤ)+4) ≠ 1 := by omega
  have h2 : (2*(m:ℤ)+4) ≠ 2 := by omega
  have h3 : (2*(m:ℤ)+4) ≠ 3 := by omega
  have heven : (2*(m:ℤ)+4) % 2 = 0 := by omega
  have hne0 : (2*(m:ℤ)+4) ≠ 0 := by omega
  have hpos : 0 < (2*(m:ℤ)+4) := by omega
  simp only [bwDelta, h1, h2, h3, heven, if_true, if_false, hne0, hpos]
  have hk : (2*(m:ℤ)+4 - 4) / 2 = (m:ℤ) := by omega
  rw [hk]
  try simp

structure BrickWallRelations (R : Type*) [CommRing R] (y : ℤ → R) (w z : R) : Prop where
  
  rel1 : ∀ m : ℤ, w * y (2*m) = y (2*m - 1) + y (2*m + 1)
  
  rel2 : ∀ m : ℤ, y (2*m - 1) * y (2*m + 3) = y (2*m + 1)^2 + w
  
  rel3 : ∀ m : ℤ, y m * y (m + 3) = y (m + 1) * y (m + 2) + 1
  
  rel4 : ∀ m : ℤ, y (2*m - 2) * y (2*m + 2) = y (2*m)^2 + z
  
  rel5 : ∀ m : ℤ, y (2*m - 1) * z = y (2*m - 2) + y (2*m)

def bwVecMax (u v : Fin 3 → ℤ) : Fin 3 → ℤ := fun i => max (u i) (v i)

theorem bwDelta_even_gen (a : ℕ) (ha : 2 ≤ a) :
    bwDelta (2*(a:ℤ)) = ![ (a:ℤ) - 1, (a:ℤ) - 2, (a:ℤ) - 2 ] := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, a = k + 2 := ⟨a - 2, by omega⟩
  have h : (2:ℤ)*((k+2:ℕ):ℤ) = 2*(k:ℤ) + 4 := by push_cast; ring
  rw [h, bwDelta_even_high]
  push_cast
  ext i; fin_cases i <;> simp
  all_goals omega

theorem bwDelta_odd_gen (a : ℕ) (ha : 2 ≤ a) :
    bwDelta (2*(a:ℤ) + 1) = ![ (a:ℤ) - 1, (a:ℤ) - 1, (a:ℤ) - 2 ] := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, a = k + 2 := ⟨a - 2, by omega⟩
  have h : (2:ℤ)*((k+2:ℕ):ℤ) + 1 = 2*((k+1:ℕ):ℤ) + 3 := by push_cast; ring
  rw [h, bwDelta_odd_high (k+1)]
  push_cast
  ext i; fin_cases i <;> simp
  all_goals omega

theorem bwDelta_odd_low_gen (a : ℕ) (ha : 2 ≤ a) :
    bwDelta (2*(a:ℤ) - 1) = ![ (a:ℤ) - 2, (a:ℤ) - 2, (a:ℤ) - 3 ] := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, a = k + 2 := ⟨a - 2, by omega⟩
  have h : (2:ℤ)*((k+2:ℕ):ℤ) - 1 = 2*(k:ℤ) + 3 := by push_cast; ring
  rw [h, bwDelta_odd_high k]
  push_cast
  ext i; fin_cases i <;> simp
  all_goals omega

theorem bwDelta_even_mid (a : ℕ) (ha : 1 ≤ a) :
    bwDelta (2*(a:ℤ) + 2) = ![ (a:ℤ), (a:ℤ) - 1, (a:ℤ) - 1 ] := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, a = k + 1 := ⟨a - 1, by omega⟩
  have h : (2:ℤ)*((k+1:ℕ):ℤ) + 2 = 2*(k:ℤ) + 4 := by push_cast; ring
  rw [h, bwDelta_even_high k]
  push_cast
  ext i; fin_cases i <;> simp
  all_goals omega

theorem bwDelta_trop_one (a : ℕ) (ha : 3 ≤ a) :
    bwW + bwDelta (2*(a:ℤ)) =
      bwVecMax (bwDelta (2*(a:ℤ) - 1)) (bwDelta (2*(a:ℤ) + 1)) := by
  rw [bwDelta_even_gen a (by omega), bwDelta_odd_low_gen a (by omega),
    bwDelta_odd_gen a (by omega)]
  ext i; fin_cases i <;> simp [bwVecMax, bwW] <;> omega

theorem bwDelta_trop_two (a : ℕ) (ha : 3 ≤ a) :
    bwDelta (2*(a:ℤ) - 1) + bwDelta (2*(a:ℤ) + 3) =
      bwVecMax (2 • bwDelta (2*(a:ℤ) + 1)) bwW := by
  have h3 : (2:ℤ)*(a:ℤ) + 3 = 2*((a+1:ℕ):ℤ) + 1 := by push_cast; ring
  rw [bwDelta_odd_low_gen a (by omega), h3,
    bwDelta_odd_gen (a+1) (by omega), bwDelta_odd_gen a (by omega)]
  ext i; fin_cases i <;> simp [bwVecMax, bwW, Pi.smul_apply] <;> omega

theorem bwDelta_trop_three_even (a : ℕ) (ha : 3 ≤ a) :
    bwDelta (2*(a:ℤ)) + bwDelta (2*(a:ℤ) + 3) =
      bwVecMax (bwDelta (2*(a:ℤ) + 1) + bwDelta (2*(a:ℤ) + 2)) 0 := by
  have h3 : (2:ℤ)*(a:ℤ) + 3 = 2*((a+1:ℕ):ℤ) + 1 := by push_cast; ring
  rw [bwDelta_even_gen a (by omega), h3, bwDelta_odd_gen (a+1) (by omega),
    bwDelta_odd_gen a (by omega), bwDelta_even_mid a (by omega)]
  ext i; fin_cases i <;> simp [bwVecMax, Pi.add_apply] <;> omega

theorem bwDelta_trop_three_odd (a : ℕ) (ha : 3 ≤ a) :
    bwDelta (2*(a:ℤ) + 1) + bwDelta (2*(a:ℤ) + 4) =
      bwVecMax (bwDelta (2*(a:ℤ) + 2) + bwDelta (2*(a:ℤ) + 3)) 0 := by
  have h3 : (2:ℤ)*(a:ℤ) + 3 = 2*((a+1:ℕ):ℤ) + 1 := by push_cast; ring
  rw [bwDelta_odd_gen a (by omega), bwDelta_even_high a,
    bwDelta_even_mid a (by omega), h3, bwDelta_odd_gen (a+1) (by omega)]
  ext i; fin_cases i <;> simp [bwVecMax, Pi.add_apply] <;> omega

theorem bwDelta_trop_four (a : ℕ) (ha : 3 ≤ a) :
    bwDelta (2*(a:ℤ) - 2) + bwDelta (2*(a:ℤ) + 2) =
      bwVecMax (2 • bwDelta (2*(a:ℤ))) bwZ := by
  have h2 : (2:ℤ)*(a:ℤ) - 2 = 2*((a-1:ℕ):ℤ) := by
    have : 1 ≤ a := by omega
    push_cast [Nat.cast_sub this]; ring
  rw [h2, bwDelta_even_gen (a-1) (by omega), bwDelta_even_mid a (by omega),
    bwDelta_even_gen a (by omega)]
  ext i; fin_cases i <;> simp [bwVecMax, bwZ, Pi.smul_apply] <;> omega

theorem bwDelta_trop_five (a : ℕ) (ha : 3 ≤ a) :
    bwDelta (2*(a:ℤ) - 1) + bwZ =
      bwVecMax (bwDelta (2*(a:ℤ) - 2)) (bwDelta (2*(a:ℤ))) := by
  have h2 : (2:ℤ)*(a:ℤ) - 2 = 2*((a-1:ℕ):ℤ) := by
    have : 1 ≤ a := by omega
    push_cast [Nat.cast_sub this]; ring
  rw [bwDelta_odd_low_gen a (by omega), h2, bwDelta_even_gen (a-1) (by omega),
    bwDelta_even_gen a (by omega)]
  ext i; fin_cases i <;> simp [bwVecMax, bwZ] <;> omega

def bwRev (v : Fin 3 → ℤ) : Fin 3 → ℤ := ![v 2, v 1, v 0]

theorem bwRev_involutive (v : Fin 3 → ℤ) : bwRev (bwRev v) = v := by
  funext i; fin_cases i <;> simp [bwRev]

theorem bwRev_add (u v : Fin 3 → ℤ) : bwRev (u + v) = bwRev u + bwRev v := by
  funext i; fin_cases i <;> simp [bwRev]

theorem bwRev_smul (c : ℤ) (v : Fin 3 → ℤ) : bwRev (c • v) = c • bwRev v := by
  funext i; fin_cases i <;> simp [bwRev]

theorem bwRev_nsmul (c : ℕ) (v : Fin 3 → ℤ) : bwRev (c • v) = c • bwRev v := by
  funext i; fin_cases i <;> simp [bwRev]

theorem bwRev_zero : bwRev (0 : Fin 3 → ℤ) = 0 := by
  funext i; fin_cases i <;> simp [bwRev]

theorem bwRev_max (u v : Fin 3 → ℤ) :
    bwRev (bwVecMax u v) = bwVecMax (bwRev u) (bwRev v) := by
  funext i; fin_cases i <;> simp [bwRev, bwVecMax]

theorem bwRev_w : bwRev bwW = bwW := by
  funext i; fin_cases i <;> simp [bwRev, bwW]

theorem bwRev_z : bwRev bwZ = bwZ := by
  funext i; fin_cases i <;> simp [bwRev, bwZ]

theorem bwDelta_rev_even_pos (n : ℕ) :
    bwDelta (4 - 2*(n:ℤ)) = bwRev (bwDelta (2*(n:ℤ))) := by
  rcases n with _ | _ | n
  · simp [bwDelta, bwRev]
  · simp [bwDelta, bwRev]
  · have hm : (2:ℤ)*((n+1+1:ℕ):ℤ) = 2*(n:ℤ)+4 := by push_cast; ring
    have h4 : 4 - (2*(n:ℤ)+4) = -(2*(n:ℤ)) := by ring
    rw [hm, h4, bwDelta_even_low n, bwDelta_even_high n]
    funext i; fin_cases i <;> simp [bwRev]

theorem bwDelta_rev_even_neg (n : ℕ) :
    bwDelta (4 - 2*(-((n:ℤ)+1))) = bwRev (bwDelta (2*(-((n:ℤ)+1)))) := by
  have h4 : 4 - 2*(-((n:ℤ)+1)) = 2*((n:ℤ)+3) := by ring
  have hm : 2*(-((n:ℤ)+1)) = -(2*((n:ℤ)+1)) := by ring
  have hm2 : (2:ℤ)*((n+1:ℕ):ℤ) = 2*((n:ℤ)+1) := by push_cast; ring
  have hm3 : (2:ℤ)*((n+3:ℕ):ℤ) = 2*((n:ℤ)+3) := by push_cast; ring
  rw [h4, hm, ← hm2, ← hm3, bwDelta_even_low (n+1), bwDelta_even_gen (n+3) (by omega)]
  funext i; fin_cases i <;> simp [bwRev]
  all_goals omega

theorem bwDelta_rev_odd_pos (n : ℕ) :
    bwDelta (4 - (2*(n:ℤ)+1)) = bwRev (bwDelta (2*(n:ℤ)+1)) := by
  rcases n with _ | _ | n
  · simp [bwDelta, bwRev]
  · simp [bwDelta, bwRev]
  · have hm : (2:ℤ)*((n+1+1:ℕ):ℤ)+1 = 2*(n:ℤ)+5 := by push_cast; ring
    have h4 : 4 - (2*(n:ℤ)+5) = 1 - 2*((n:ℤ)+1) := by ring
    have hm2 : (2:ℤ)*((n+2:ℕ):ℤ)+1 = 2*(n:ℤ)+5 := by push_cast; ring
    have hm3 : (2:ℤ)*((n+1:ℕ):ℤ) = 2*((n:ℤ)+1) := by push_cast; ring
    rw [hm, h4, ← hm2, ← hm3, bwDelta_odd_low (n+1), bwDelta_odd_gen (n+2) (by omega)]
    funext i; fin_cases i <;> simp [bwRev]
    all_goals omega

theorem bwDelta_rev_odd_neg (n : ℕ) :
    bwDelta (4 - (2*(-((n:ℤ)+1))+1)) = bwRev (bwDelta (2*(-((n:ℤ)+1))+1)) := by
  have h4 : 4 - (2*(-((n:ℤ)+1))+1) = 2*((n:ℤ)+1)+3 := by ring
  have hm : 2*(-((n:ℤ)+1))+1 = 1 - 2*((n:ℤ)+1) := by ring
  have hm2 : (2:ℤ)*((n+1:ℕ):ℤ)+3 = 2*((n:ℤ)+1)+3 := by push_cast; ring
  have hm3 : (2:ℤ)*((n+1:ℕ):ℤ) = 2*((n:ℤ)+1) := by push_cast; ring
  rw [h4, hm, ← hm2, ← hm3, bwDelta_odd_low (n+1), bwDelta_odd_high (n+1)]
  funext i; fin_cases i <;> simp [bwRev]

theorem bwDelta_rev (m : ℤ) : bwDelta (4 - m) = bwRev (bwDelta m) := by
  rcases Int.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hm : m = 2 * k := by rw [hk]; ring
    rw [hm]
    by_cases hk0 : 0 ≤ k
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk0
      exact bwDelta_rev_even_pos n
    · obtain ⟨n, hn⟩ := Int.eq_negSucc_of_lt_zero (by omega : k < 0)
      have hkn : k = -((n:ℤ)+1) := by rw [hn, Int.negSucc_eq]
      simpa only [hkn] using bwDelta_rev_even_neg n
  · have hm : m = 2 * k + 1 := by rw [hk]
    rw [hm]
    by_cases hk0 : 0 ≤ k
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk0
      exact bwDelta_rev_odd_pos n
    · obtain ⟨n, hn⟩ := Int.eq_negSucc_of_lt_zero (by omega : k < 0)
      have hkn : k = -((n:ℤ)+1) := by rw [hn, Int.negSucc_eq]
      simpa only [hkn] using bwDelta_rev_odd_neg n

theorem bwVecMax_comm (u v : Fin 3 → ℤ) : bwVecMax u v = bwVecMax v u := by
  funext i; simp [bwVecMax, max_comm]

theorem bwDelta_trop_one_reflect (m : ℤ)
    (h : bwW + bwDelta (2*m) = bwVecMax (bwDelta (2*m-1)) (bwDelta (2*m+1))) :
    bwW + bwDelta (2*(2-m)) = bwVecMax (bwDelta (2*(2-m)-1)) (bwDelta (2*(2-m)+1)) := by
  have h' := congrArg bwRev h
  simp only [bwRev_add, bwRev_max, bwRev_w, ← bwDelta_rev] at h'
  rw [show 4 - 2*m = 2*(2-m) by ring,
    show 4 - (2*m-1) = 2*(2-m)+1 by ring,
    show 4 - (2*m+1) = 2*(2-m)-1 by ring] at h'
  rw [bwVecMax_comm]
  exact h'

theorem bwDelta_trop_two_reflect (m : ℤ)
    (h : bwDelta (2*m-1) + bwDelta (2*m+3) =
      bwVecMax (2 • bwDelta (2*m+1)) bwW) :
    bwDelta (2*(1-m)-1) + bwDelta (2*(1-m)+3) =
      bwVecMax (2 • bwDelta (2*(1-m)+1)) bwW := by
  have h' := congrArg bwRev h
  simp only [bwRev_add, bwRev_max, bwRev_w, bwRev_nsmul, ← bwDelta_rev] at h'
  rw [show 4 - (2*m-1) = 2*(1-m)+3 by ring,
    show 4 - (2*m+3) = 2*(1-m)-1 by ring,
    show 4 - (2*m+1) = 2*(1-m)+1 by ring] at h'
  rw [add_comm]
  exact h'

theorem bwDelta_trop_three_reflect (m : ℤ)
    (h : bwDelta m + bwDelta (m+3) =
      bwVecMax (bwDelta (m+1) + bwDelta (m+2)) 0) :
    bwDelta (1-m) + bwDelta ((1-m)+3) =
      bwVecMax (bwDelta ((1-m)+1) + bwDelta ((1-m)+2)) 0 := by
  have h' := congrArg bwRev h
  simp only [bwRev_add, bwRev_max, bwRev_zero, ← bwDelta_rev] at h'
  rw [show 4 - m = (1-m)+3 by ring,
    show 4 - (m+3) = 1-m by ring,
    show 4 - (m+1) = (1-m)+2 by ring,
    show 4 - (m+2) = (1-m)+1 by ring] at h'
  have hL : bwDelta (1-m) + bwDelta ((1-m)+3) = bwDelta ((1-m)+3) + bwDelta (1-m) :=
    add_comm _ _
  have hR : bwDelta ((1-m)+1) + bwDelta ((1-m)+2) =
      bwDelta ((1-m)+2) + bwDelta ((1-m)+1) := add_comm _ _
  rw [hL, hR]
  exact h'

theorem bwDelta_trop_four_reflect (m : ℤ)
    (h : bwDelta (2*m-2) + bwDelta (2*m+2) =
      bwVecMax (2 • bwDelta (2*m)) bwZ) :
    bwDelta (2*(2-m)-2) + bwDelta (2*(2-m)+2) =
      bwVecMax (2 • bwDelta (2*(2-m))) bwZ := by
  have h' := congrArg bwRev h
  simp only [bwRev_add, bwRev_max, bwRev_nsmul, bwRev_z, ← bwDelta_rev] at h'
  rw [show 4 - (2*m-2) = 2*(2-m)+2 by ring,
    show 4 - (2*m+2) = 2*(2-m)-2 by ring,
    show 4 - 2*m = 2*(2-m) by ring] at h'
  rw [add_comm]
  exact h'

theorem bwDelta_trop_five_reflect (m : ℤ)
    (h : bwDelta (2*m-1) + bwZ = bwVecMax (bwDelta (2*m-2)) (bwDelta (2*m))) :
    bwDelta (2*(3-m)-1) + bwZ = bwVecMax (bwDelta (2*(3-m)-2)) (bwDelta (2*(3-m))) := by
  have h' := congrArg bwRev h
  simp only [bwRev_add, bwRev_max, bwRev_z, ← bwDelta_rev] at h'
  rw [show 4 - (2*m-1) = 2*(3-m)-1 by ring,
    show 4 - (2*m-2) = 2*(3-m) by ring,
    show 4 - 2*m = 2*(3-m)-2 by ring] at h'
  rw [bwVecMax_comm]
  exact h'

theorem bwDelta_trop_one_ge3 (m : ℤ) (hm : 3 ≤ m) :
    bwW + bwDelta (2*m) = bwVecMax (bwDelta (2*m-1)) (bwDelta (2*m+1)) := by
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ m)
  have ha3 : 3 ≤ a := by omega
  simpa [ha] using bwDelta_trop_one a ha3

theorem bwDelta_trop_two_ge3 (m : ℤ) (hm : 3 ≤ m) :
    bwDelta (2*m-1) + bwDelta (2*m+3) = bwVecMax (2 • bwDelta (2*m+1)) bwW := by
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ m)
  have ha3 : 3 ≤ a := by omega
  simpa [ha] using bwDelta_trop_two a ha3

theorem bwDelta_trop_four_ge3 (m : ℤ) (hm : 3 ≤ m) :
    bwDelta (2*m-2) + bwDelta (2*m+2) = bwVecMax (2 • bwDelta (2*m)) bwZ := by
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ m)
  have ha3 : 3 ≤ a := by omega
  simpa [ha] using bwDelta_trop_four a ha3

theorem bwDelta_trop_five_ge3 (m : ℤ) (hm : 3 ≤ m) :
    bwDelta (2*m-1) + bwZ = bwVecMax (bwDelta (2*m-2)) (bwDelta (2*m)) := by
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ m)
  have ha3 : 3 ≤ a := by omega
  simpa [ha] using bwDelta_trop_five a ha3

theorem bwDelta_trop_three_ge6 (m : ℤ) (hm : 6 ≤ m) :
    bwDelta m + bwDelta (m+3) = bwVecMax (bwDelta (m+1) + bwDelta (m+2)) 0 := by
  rcases Int.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hmk : m = 2*k := by rw [hk]; ring
    have hk3 : 3 ≤ k := by omega
    obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ k)
    have ha3 : 3 ≤ a := by omega
    have hm' : m = 2*(a:ℤ) := by rw [hmk, ha]
    simpa [hm'] using bwDelta_trop_three_even a ha3
  · have hmk : m = 2*k+1 := by rw [hk]
    have hk3 : 3 ≤ k := by omega
    obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ k)
    have ha3 : 3 ≤ a := by omega
    have hm' : m = 2*(a:ℤ)+1 := by rw [hmk, ha]
    rw [hm']
    have e1 : (2*(a:ℤ)+1)+3 = 2*(a:ℤ)+4 := by ring
    have e2 : (2*(a:ℤ)+1)+1 = 2*(a:ℤ)+2 := by ring
    have e3 : (2*(a:ℤ)+1)+2 = 2*(a:ℤ)+3 := by ring
    rw [e1, e2, e3]
    exact bwDelta_trop_three_odd a ha3

theorem bwDelta_trop_one_all (m : ℤ) :
    bwW + bwDelta (2*m) = bwVecMax (bwDelta (2*m-1)) (bwDelta (2*m+1)) := by
  by_cases hm : 3 ≤ m
  · exact bwDelta_trop_one_ge3 m hm
  · by_cases hm2 : 0 ≤ m
    · have hm3 : m ≤ 2 := by omega
      interval_cases m <;> decide
    · have hn : 3 ≤ 2 - m := by omega
      have hpos := bwDelta_trop_one_ge3 (2-m) hn
      have := bwDelta_trop_one_reflect (2-m) hpos
      simpa using this

theorem bwDelta_trop_two_all (m : ℤ) :
    bwDelta (2*m-1) + bwDelta (2*m+3) = bwVecMax (2 • bwDelta (2*m+1)) bwW := by
  by_cases hm : 3 ≤ m
  · exact bwDelta_trop_two_ge3 m hm
  · by_cases hm2 : 0 ≤ m
    · have hm3 : m ≤ 2 := by omega
      interval_cases m <;> decide
    · by_cases hm1 : m = -1
      · subst hm1; decide
      · have hn : 3 ≤ 1 - m := by omega
        have hpos := bwDelta_trop_two_ge3 (1-m) hn
        have := bwDelta_trop_two_reflect (1-m) hpos
        simpa using this

theorem bwDelta_trop_three_all (m : ℤ) :
    bwDelta m + bwDelta (m+3) = bwVecMax (bwDelta (m+1) + bwDelta (m+2)) 0 := by
  by_cases hm : 6 ≤ m
  · exact bwDelta_trop_three_ge6 m hm
  · by_cases hm2 : -4 ≤ m
    · have hm3 : m ≤ 5 := by omega
      interval_cases m <;> decide
    · have hn : 6 ≤ 1 - m := by omega
      have hpos := bwDelta_trop_three_ge6 (1-m) hn
      have := bwDelta_trop_three_reflect (1-m) hpos
      simpa using this

theorem bwDelta_trop_four_all (m : ℤ) :
    bwDelta (2*m-2) + bwDelta (2*m+2) = bwVecMax (2 • bwDelta (2*m)) bwZ := by
  by_cases hm : 3 ≤ m
  · exact bwDelta_trop_four_ge3 m hm
  · by_cases hm2 : 0 ≤ m
    · have hm3 : m ≤ 2 := by omega
      interval_cases m <;> decide
    · have hn : 3 ≤ 2 - m := by omega
      have hpos := bwDelta_trop_four_ge3 (2-m) hn
      have := bwDelta_trop_four_reflect (2-m) hpos
      simpa using this

theorem bwDelta_trop_five_all (m : ℤ) :
    bwDelta (2*m-1) + bwZ = bwVecMax (bwDelta (2*m-2)) (bwDelta (2*m)) := by
  by_cases hm : 3 ≤ m
  · exact bwDelta_trop_five_ge3 m hm
  · by_cases hm2 : 1 ≤ m
    · have hm3 : m ≤ 2 := by omega
      interval_cases m <;> decide
    · have hn : 3 ≤ 3 - m := by omega
      have hpos := bwDelta_trop_five_ge3 (3-m) hn
      have := bwDelta_trop_five_reflect (3-m) hpos
      simpa using this

end Cluster

namespace Cluster

def laurentSubring {K : Type*} [Field K] (S : Set K) : Subring K :=
  Subring.closure (S ∪ {y | ∃ x ∈ S, y = x⁻¹})

theorem subset_laurentSubring {K : Type*} [Field K] {S : Set K} {x : K} (hx : x ∈ S) :
    x ∈ laurentSubring S :=
  Subring.subset_closure (Or.inl hx)

theorem inv_mem_laurentSubring {K : Type*} [Field K] {S : Set K} {x : K} (hx : x ∈ S) :
    x⁻¹ ∈ laurentSubring S :=
  Subring.subset_closure (Or.inr ⟨x, hx, rfl⟩)

theorem rankOne_laurent {K : Type*} [Field K] {x p p' : K} (hx : x ≠ 0)
    (hpp : p + p' ∈ laurentSubring ({x} : Set K)) :
    (p + p') / x ∈ laurentSubring ({x} : Set K) := by
  rw [div_eq_mul_inv]
  exact (laurentSubring ({x} : Set K)).mul_mem hpp (inv_mem_laurentSubring (by simp))

theorem rankOne_double {K : Type*} [Field K] {x c : K} (hx : x ≠ 0) (hc : c ≠ 0) :
    c / (c / x) = x := by
  field_simp

section A2

variable {K : Type*} [Field K]

noncomputable def a2x3 (x1 x2 : K) : K := (x2 + 1) / x1

noncomputable def a2x4 (x1 x2 : K) : K := (x1 + x2 + 1) / (x1 * x2)

noncomputable def a2x5 (x1 x2 : K) : K := (x1 + 1) / x2

variable (x1 x2 : K) (hx1 : x1 ≠ 0) (hx2 : x2 ≠ 0)
include hx1 hx2

theorem a2_exchange1 : x1 * a2x3 x1 x2 = x2 + 1 := by
  unfold a2x3
  field_simp

theorem a2_exchange2 : x2 * a2x4 x1 x2 = a2x3 x1 x2 + 1 := by
  unfold a2x4 a2x3
  field_simp
  ring

theorem a2_exchange3 : a2x3 x1 x2 * a2x5 x1 x2 = a2x4 x1 x2 + 1 := by
  unfold a2x3 a2x4 a2x5
  field_simp
  ring

theorem a2_exchange4 : a2x4 x1 x2 * x1 = a2x5 x1 x2 + 1 := by
  unfold a2x4 a2x5
  field_simp
  ring

theorem a2_exchange5 : a2x5 x1 x2 * x2 = x1 + 1 := by
  unfold a2x5
  field_simp

theorem a2x3_laurent :
    a2x3 x1 x2 ∈ laurentSubring ({x1, x2} : Set K) := by
  have hx1' : x1 ∈ laurentSubring ({x1, x2} : Set K) :=
    subset_laurentSubring (by simp)
  have hx1inv : x1⁻¹ ∈ laurentSubring ({x1, x2} : Set K) :=
    inv_mem_laurentSubring (by simp)
  have hx2' : x2 ∈ laurentSubring ({x1, x2} : Set K) :=
    subset_laurentSubring (by simp)
  have hone : (1 : K) ∈ laurentSubring ({x1, x2} : Set K) := one_mem _
  unfold a2x3
  rw [div_eq_mul_inv]
  exact (laurentSubring ({x1, x2} : Set K)).mul_mem (Subring.add_mem _ hx2' hone) hx1inv

theorem a2x4_laurent :
    a2x4 x1 x2 ∈ laurentSubring ({x1, x2} : Set K) := by
  have hx1' : x1 ∈ laurentSubring ({x1, x2} : Set K) :=
    subset_laurentSubring (by simp)
  have hx2' : x2 ∈ laurentSubring ({x1, x2} : Set K) :=
    subset_laurentSubring (by simp)
  have hx1inv : x1⁻¹ ∈ laurentSubring ({x1, x2} : Set K) :=
    inv_mem_laurentSubring (by simp)
  have hx2inv : x2⁻¹ ∈ laurentSubring ({x1, x2} : Set K) :=
    inv_mem_laurentSubring (by simp)
  have hone : (1 : K) ∈ laurentSubring ({x1, x2} : Set K) := one_mem _
  unfold a2x4
  rw [div_eq_mul_inv, mul_inv]
  exact (laurentSubring ({x1, x2} : Set K)).mul_mem
    (Subring.add_mem _ (Subring.add_mem _ hx1' hx2') hone)
    (Subring.mul_mem _ hx1inv hx2inv)

theorem a2x5_laurent :
    a2x5 x1 x2 ∈ laurentSubring ({x1, x2} : Set K) := by
  have hx1' : x1 ∈ laurentSubring ({x1, x2} : Set K) :=
    subset_laurentSubring (by simp)
  have hx2inv : x2⁻¹ ∈ laurentSubring ({x1, x2} : Set K) :=
    inv_mem_laurentSubring (by simp)
  have hone : (1 : K) ∈ laurentSubring ({x1, x2} : Set K) := one_mem _
  unfold a2x5
  rw [div_eq_mul_inv]
  exact (laurentSubring ({x1, x2} : Set K)).mul_mem (Subring.add_mem _ hx1' hone) hx2inv

theorem a2_all_laurent :
    x1 ∈ laurentSubring ({x1, x2} : Set K) ∧
    x2 ∈ laurentSubring ({x1, x2} : Set K) ∧
    a2x3 x1 x2 ∈ laurentSubring ({x1, x2} : Set K) ∧
    a2x4 x1 x2 ∈ laurentSubring ({x1, x2} : Set K) ∧
    a2x5 x1 x2 ∈ laurentSubring ({x1, x2} : Set K) :=
  ⟨subset_laurentSubring (by simp), subset_laurentSubring (by simp),
   a2x3_laurent x1 x2 hx1 hx2, a2x4_laurent x1 x2 hx1 hx2, a2x5_laurent x1 x2 hx1 hx2⟩

theorem a2_period (hx4 : a2x4 x1 x2 ≠ 0) (hx5 : a2x5 x1 x2 ≠ 0) :
    (a2x5 x1 x2 + 1) / a2x4 x1 x2 = x1 ∧
    (x1 + 1) / a2x5 x1 x2 = x2 := by
  constructor
  · rw [← a2_exchange4 x1 x2 hx1 hx2, mul_comm (a2x4 x1 x2) x1]
    exact mul_div_cancel_right₀ x1 hx4
  · rw [← a2_exchange5 x1 x2 hx1 hx2]
    exact mul_div_cancel_left₀ x2 hx5

end A2

end Cluster

namespace Cluster

open Matrix

variable {n : ℕ} {K : Type*} [Field K]

noncomputable def monomialProdB (x : Fin n → K) (b : Fin n → ℤ) : K :=
  ∏ i, x i ^ b i

noncomputable def exchangeVar (x : Fin n → K) (B : Matrix (Fin n) (Fin n) ℤ)
    (k : Fin n) : K :=
  (monomialProdB x (fun i => max (B i k) 0) +
    monomialProdB x (fun i => max (-(B i k)) 0)) / x k

theorem exchange_relation (x : Fin n → K) (B : Matrix (Fin n) (Fin n) ℤ) (k : Fin n)
    (hx : x k ≠ 0) :
    x k * exchangeVar x B k =
      monomialProdB x (fun i => max (B i k) 0) +
        monomialProdB x (fun i => max (-(B i k)) 0) := by
  unfold exchangeVar
  field_simp

noncomputable def mutateCluster (x : Fin n → K) (B : Matrix (Fin n) (Fin n) ℤ)
    (k : Fin n) : Fin n → K :=
  Function.update x k (exchangeVar x B k)

inductive Reachable (B : Matrix (Fin n) (Fin n) ℤ) (x₀ : Fin n → K) :
    (Fin n → K) → Prop
  | refl : Reachable B x₀ x₀
  | step {x : Fin n → K} (h : Reachable B x₀ x) (k : Fin n) :
      Reachable B x₀ (mutateCluster x B k)

noncomputable def clusterAlgebra (B : Matrix (Fin n) (Fin n) ℤ) (x₀ : Fin n → K) :
    Subring K :=
  Subring.closure {y : K | ∃ x : Fin n → K, Reachable B x₀ x ∧ ∃ i : Fin n, x i = y}

theorem initial_mem_clusterAlgebra (B : Matrix (Fin n) (Fin n) ℤ) (x₀ : Fin n → K)
    (i : Fin n) : x₀ i ∈ clusterAlgebra B x₀ :=
  Subring.subset_closure ⟨x₀, Reachable.refl, i, rfl⟩

theorem reachable_mem_clusterAlgebra (B : Matrix (Fin n) (Fin n) ℤ) (x₀ : Fin n → K)
    {x : Fin n → K} (h : Reachable B x₀ x) (i : Fin n) : x i ∈ clusterAlgebra B x₀ :=
  Subring.subset_closure ⟨x, h, i, rfl⟩

theorem exchangeVar_rank1 (x : Fin 1 → K) :
    exchangeVar x (0 : Matrix (Fin 1) (Fin 1) ℤ) 0 = 2 / x 0 := by
  unfold exchangeVar monomialProdB
  simp
  ring

theorem rankOne_mutate_twice [CharZero K] (x : Fin 1 → K) (hx : x 0 ≠ 0) :
    (mutateCluster (mutateCluster x (0 : Matrix (Fin 1) (Fin 1) ℤ) 0)
      (0 : Matrix (Fin 1) (Fin 1) ℤ) 0) 0 = x 0 := by
  unfold mutateCluster exchangeVar monomialProdB
  simp

theorem rankOne_reachable [CharZero K] (x₀ : Fin 1 → K) (hx : x₀ 0 ≠ 0)
    {x : Fin 1 → K} (h : Reachable (0 : Matrix (Fin 1) (Fin 1) ℤ) x₀ x) :
    x 0 = x₀ 0 ∨ x 0 = 2 * (x₀ 0)⁻¹ := by
  induction h with
  | refl => exact Or.inl rfl
  | step hrec k ih =>
    
    have hk : k = 0 := Subsingleton.elim k 0
    subst hk
    simp only [mutateCluster, Function.update_self]
    rw [exchangeVar_rank1]
    rcases ih with h1 | h2
    · right
      rw [h1, div_eq_mul_inv]
    · left
      rw [h2]
      have h2ne : (2 : K) ≠ 0 := by norm_num
      have hxne : x₀ 0 ≠ 0 := hx
      field_simp

theorem rankOne_reachable_laurent [CharZero K] (x₀ : Fin 1 → K) (hx : x₀ 0 ≠ 0)
    {x : Fin 1 → K} (h : Reachable (0 : Matrix (Fin 1) (Fin 1) ℤ) x₀ x) (i : Fin 1) :
    x i ∈ laurentSubring (Set.range x₀) := by
  fin_cases i
  change x 0 ∈ laurentSubring (Set.range x₀)
  rcases rankOne_reachable x₀ hx h with h1 | h2
  · rw [h1]
    exact subset_laurentSubring (Set.mem_range_self 0)
  · rw [h2]
    have hinv : (x₀ 0)⁻¹ ∈ laurentSubring (Set.range x₀) :=
      inv_mem_laurentSubring (Set.mem_range_self 0)
    have htwo : (2 : K) ∈ laurentSubring (Set.range x₀) := by
      have hone : (1 : K) ∈ laurentSubring (Set.range x₀) := one_mem _
      have := (laurentSubring (Set.range x₀)).add_mem hone hone
      simpa using this
    exact (laurentSubring (Set.range x₀)).mul_mem htwo hinv

theorem rankOne_clusterAlgebra_le_laurent [CharZero K] (x₀ : Fin 1 → K)
    (hx : x₀ 0 ≠ 0) :
    clusterAlgebra (0 : Matrix (Fin 1) (Fin 1) ℤ) x₀ ≤ laurentSubring (Set.range x₀) := by
  apply Subring.closure_le.mpr
  rintro y ⟨x, hxr, i, rfl⟩
  exact rankOne_reachable_laurent x₀ hx hxr i

end Cluster

namespace Cluster

class SemiField (P : Type*) extends CommGroup P where
  
  addd : P → P → P
  add_comm : ∀ a b : P, addd a b = addd b a
  add_assoc : ∀ a b c : P, addd (addd a b) c = addd a (addd b c)
  add_mul : ∀ a b c : P, addd a b * c = addd (a * c) (b * c)

infixl:65 " ⊕ₛ " => SemiField.addd

namespace SemiField

variable {P : Type*} [SemiField P]

theorem mul_addd (a b c : P) : a * (b ⊕ₛ c) = (a * b) ⊕ₛ (a * c) := by
  rw [mul_comm a (b ⊕ₛ c), SemiField.add_mul, mul_comm b a, mul_comm c a]

def normLeft (u : P) : P := u * (1 ⊕ₛ u)⁻¹

def normRight (u : P) : P := (1 ⊕ₛ u)⁻¹

theorem normLeft_add_normRight (u : P) : normLeft u ⊕ₛ normRight u = 1 := by
  unfold normLeft normRight
  have h : (u ⊕ₛ 1) * (1 ⊕ₛ u)⁻¹ = (u * (1 ⊕ₛ u)⁻¹) ⊕ₛ ((1 ⊕ₛ u)⁻¹) := by
    rw [SemiField.add_mul, one_mul]
  rw [← h, SemiField.add_comm u 1, mul_inv_cancel]

theorem normLeft_ratio (p p' : P) (h : p ⊕ₛ p' = 1) :
    normLeft (p * p'⁻¹) = p ∧ normRight (p * p'⁻¹) = p' := by
  have hone : 1 ⊕ₛ (p * p'⁻¹) = p'⁻¹ := by
    calc 1 ⊕ₛ (p * p'⁻¹) = (p * p'⁻¹) ⊕ₛ 1 := SemiField.add_comm _ _
      _ = (p * p'⁻¹) ⊕ₛ (p' * p'⁻¹) := by rw [mul_inv_cancel]
      _ = (p ⊕ₛ p') * p'⁻¹ := (SemiField.add_mul p p' p'⁻¹).symm
      _ = 1 * p'⁻¹ := by rw [h]
      _ = p'⁻¹ := one_mul _
  constructor
  · unfold normLeft
    rw [hone, inv_inv]
    group
  · unfold normRight
    rw [hone, inv_inv]

theorem ratio_mul_inv (u : P) : u * u⁻¹ = 1 := mul_inv_cancel u

theorem eq_one_of_mul_self {p : P} (h : p * p = 1) : p = 1 := by
  have key : p * (p ⊕ₛ 1) = p ⊕ₛ 1 := by
    calc p * (p ⊕ₛ 1) = (p * p) ⊕ₛ (p * 1) := SemiField.mul_addd p p 1
      _ = 1 ⊕ₛ p := by rw [h, mul_one]
      _ = p ⊕ₛ 1 := SemiField.add_comm 1 p
  have hcancel : p * (p ⊕ₛ 1) = 1 * (p ⊕ₛ 1) := by rw [key, one_mul]
  exact mul_right_cancel hcancel

end SemiField

structure Trop (ι : Type*) where
  
  exp : ι → ℤ

namespace Trop

@[ext] theorem ext {p q : Trop ι} (h : p.exp = q.exp) : p = q := by
  cases p; cases q; simp_all

def mul (p q : Trop ι) : Trop ι := ⟨p.exp + q.exp⟩

def one : Trop ι := ⟨0⟩

def inv (p : Trop ι) : Trop ι := ⟨-p.exp⟩

@[simp] theorem exp_mul (p q : Trop ι) : (mul p q).exp = p.exp + q.exp := rfl
@[simp] theorem exp_one : (one : Trop ι).exp = 0 := rfl
@[simp] theorem exp_inv (p : Trop ι) : (inv p).exp = -p.exp := rfl

instance : CommGroup (Trop ι) where
  mul := mul
  one := one
  inv := inv
  mul_assoc p q r := by
    show mul (mul p q) r = mul p (mul q r)
    apply Trop.ext; funext i; simp [exp_mul]; ring
  one_mul p := by
    show mul one p = p
    apply Trop.ext; funext i; simp [exp_mul]
  mul_one p := by
    show mul p one = p
    apply Trop.ext; funext i; simp [exp_mul]
  inv_mul_cancel p := by
    show mul (inv p) p = one
    apply Trop.ext; funext i; simp [exp_mul]
  mul_comm p q := by
    show mul p q = mul q p
    apply Trop.ext; funext i; simp [exp_mul]; ring

def addd (p q : Trop ι) : Trop ι := ⟨fun i => min (p.exp i) (q.exp i)⟩

@[simp] theorem exp_addd (p q : Trop ι) :
    (addd p q).exp = fun i => min (p.exp i) (q.exp i) := rfl

instance : SemiField (Trop ι) where
  addd := addd
  add_comm p q := by
    show addd p q = addd q p
    apply Trop.ext; funext i; simp [exp_addd, min_comm]
  add_assoc p q r := by
    show addd (addd p q) r = addd p (addd q r)
    apply Trop.ext; funext i; simp [exp_addd, min_assoc]
  add_mul p q r := by
    show mul (addd p q) r = addd (mul p r) (mul q r)
    apply Trop.ext; funext i
    simp only [exp_mul, exp_addd, Pi.add_apply]
    exact (min_add_add_right (p.exp i) (q.exp i) (r.exp i)).symm

def Coprime (p q : Trop ι) : Prop := ∀ i, min (p.exp i) (q.exp i) = 0

def geomCoeff (C : Matrix ι (Fin n) ℤ) (j : Fin n) : Trop ι := ⟨fun i => C i j⟩

@[simp] theorem geomCoeff_exp (C : Matrix ι (Fin n) ℤ) (j : Fin n) :
    (geomCoeff C j).exp = fun i => C i j := rfl

theorem geomCoeff_add_eq_one_iff {C C' : Matrix ι (Fin n) ℤ} (j : Fin n) :
    geomCoeff C j ⊕ₛ geomCoeff C' j = 1 ↔ Coprime (geomCoeff C j) (geomCoeff C' j) := by
  constructor
  · intro h i
    have h' := congrArg Trop.exp h
    have h2 : (geomCoeff C j ⊕ₛ geomCoeff C' j).exp =
        fun i => min (C i j) (C' i j) := by
      show (addd (geomCoeff C j) (geomCoeff C' j)).exp = _
      rfl
    rw [h2] at h'
    rw [show (1 : Trop ι) = one from rfl, exp_one] at h'
    simpa [Coprime, geomCoeff] using congrFun h' i
  · intro h
    show addd (geomCoeff C j) (geomCoeff C' j) = 1
    apply Trop.ext
    funext i
    show (addd (geomCoeff C j) (geomCoeff C' j)).exp i = (one : Trop ι).exp i
    simpa [Coprime, geomCoeff, exp_addd] using h i

end Trop

def mutateGeomCoeff {ι : Type*} (B : Matrix (Fin n) (Fin n) ℤ)
    (C : Matrix ι (Fin n) ℤ) (k : Fin n) : Matrix ι (Fin n) ℤ :=
  fun i j => if j = k then - C i j else C i j + mutCoeff (C i k) (B k j)

theorem mutateGeomCoeff_col {ι : Type*} (B : Matrix (Fin n) (Fin n) ℤ)
    (C : Matrix ι (Fin n) ℤ) (k : Fin n) (i : ι) :
    mutateGeomCoeff B C k i k = - C i k := by
  simp [mutateGeomCoeff]

theorem mutateGeomCoeff_other {ι : Type*} (B : Matrix (Fin n) (Fin n) ℤ)
    (C : Matrix ι (Fin n) ℤ) {j k : Fin n} (h : j ≠ k) (i : ι) :
    mutateGeomCoeff B C k i j = C i j + mutCoeff (C i k) (B k j) := by
  simp [mutateGeomCoeff, h]

end Cluster

namespace Cluster
namespace SemiField

variable {P : Type*} [SemiField P]

theorem one_addd_inv (u : P) : 1 ⊕ₛ u⁻¹ = (1 ⊕ₛ u) * u⁻¹ := by
  rw [SemiField.add_mul, one_mul, mul_inv_cancel, SemiField.add_comm]

end SemiField
end Cluster

open Matrix

namespace Cluster

def rank2Matrix (b c : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![0, b; -c, 0]

@[simp] theorem rank2Matrix_00 (b c : ℤ) : rank2Matrix b c 0 0 = 0 := by
  simp [rank2Matrix]
@[simp] theorem rank2Matrix_01 (b c : ℤ) : rank2Matrix b c 0 1 = b := by
  simp [rank2Matrix]
@[simp] theorem rank2Matrix_10 (b c : ℤ) : rank2Matrix b c 1 0 = -c := by
  simp [rank2Matrix]
@[simp] theorem rank2Matrix_11 (b c : ℤ) : rank2Matrix b c 1 1 = 0 := by
  simp [rank2Matrix]

theorem rank2_mutate (b c : ℤ) (hb : 0 ≤ b) (hc : 0 ≤ c) (k : Fin 2) :
    mutate (rank2Matrix b c) k = !![0, -b; c, 0] := by
  fin_cases k
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [rank2Matrix, mutate] <;>
      rw [mutCoeff_eq_zero_of_mul_nonpos (by nlinarith : -c * b ≤ 0)]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [rank2Matrix, mutate] <;>
      rw [mutCoeff_eq_zero_of_mul_nonpos (by nlinarith : b * -c ≤ 0)]

theorem rank2_mutate_eq_neg (b c : ℤ) (hb : 0 ≤ b) (hc : 0 ≤ c) (k : Fin 2) :
    mutate (rank2Matrix b c) k = - rank2Matrix b c := by
  rw [rank2_mutate b c hb hc k]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rank2Matrix]

theorem rank2_signSkew (b c : ℤ) (hb : 0 < b) (hc : 0 < c) :
    IsSignSkewSymmetric (rank2Matrix b c) := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨by simpa using hb, by simp; linarith⟩)
  · exact Or.inr (Or.inr ⟨by simp; linarith, by simpa using hb⟩)
  · exact Or.inl ⟨rfl, rfl⟩

theorem rank2_skewSymmetrizable (b c : ℤ) (hb : 0 < b) (hc : 0 < c) :
    IsSkewSymmetrizable (rank2Matrix b c) := by
  refine ⟨fun i => if i = 0 then c.natAbs else b.natAbs, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact Int.natAbs_pos.mpr (ne_of_gt hc)
    · exact Int.natAbs_pos.mpr (ne_of_gt hb)
  · intro i j
    have hc' : ((c.natAbs : ℕ) : ℤ) = c := by
      rw [Int.natAbs_of_nonneg (le_of_lt hc)]
    have hb' : ((b.natAbs : ℕ) : ℤ) = b := by
      rw [Int.natAbs_of_nonneg (le_of_lt hb)]
    fin_cases i <;> fin_cases j <;> simp [rank2Matrix, hc', hb'] <;> ring

theorem rank2_cartan (b c : ℤ) (hb : 0 < b) (hc : 0 < c) :
    cartanCounterpart (rank2Matrix b c) = !![2, -b; -c, 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cartanCounterpart, rank2Matrix, abs_of_pos hb, abs_of_pos hc]

def rank3Matrix (α β γ : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![0, 2 * α, -2 * α * β; -β * γ, 0, 2 * β; γ, -α * γ, 0]

@[simp] theorem rank3Matrix_00 (α β γ : ℤ) : rank3Matrix α β γ 0 0 = 0 := by
  simp [rank3Matrix]
@[simp] theorem rank3Matrix_01 (α β γ : ℤ) : rank3Matrix α β γ 0 1 = 2 * α := by
  simp [rank3Matrix]
@[simp] theorem rank3Matrix_02 (α β γ : ℤ) : rank3Matrix α β γ 0 2 = -2 * α * β := by
  simp [rank3Matrix]
@[simp] theorem rank3Matrix_10 (α β γ : ℤ) : rank3Matrix α β γ 1 0 = -β * γ := by
  simp [rank3Matrix]
@[simp] theorem rank3Matrix_11 (α β γ : ℤ) : rank3Matrix α β γ 1 1 = 0 := by
  simp [rank3Matrix]
@[simp] theorem rank3Matrix_12 (α β γ : ℤ) : rank3Matrix α β γ 1 2 = 2 * β := by
  simp [rank3Matrix]
@[simp] theorem rank3Matrix_20 (α β γ : ℤ) : rank3Matrix α β γ 2 0 = γ := by
  simp [rank3Matrix]
@[simp] theorem rank3Matrix_21 (α β γ : ℤ) : rank3Matrix α β γ 2 1 = -α * γ := by
  simp [rank3Matrix]
@[simp] theorem rank3Matrix_22 (α β γ : ℤ) : rank3Matrix α β γ 2 2 = 0 := by
  simp [rank3Matrix]

theorem rank3_signSkew (α β γ : ℤ) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) :
    IsSignSkewSymmetric (rank3Matrix α β γ) := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact Or.inl ⟨rfl, rfl⟩
  · refine Or.inr (Or.inl ⟨?_, ?_⟩) <;> simp <;> nlinarith
  · refine Or.inr (Or.inr ⟨?_, ?_⟩) <;> simp <;> nlinarith
  · refine Or.inr (Or.inr ⟨?_, ?_⟩) <;> simp <;> nlinarith
  · exact Or.inl ⟨rfl, rfl⟩
  · refine Or.inr (Or.inl ⟨?_, ?_⟩) <;> simp <;> nlinarith
  · refine Or.inr (Or.inl ⟨?_, ?_⟩) <;> simp <;> nlinarith
  · refine Or.inr (Or.inr ⟨?_, ?_⟩) <;> simp <;> nlinarith
  · exact Or.inl ⟨rfl, rfl⟩

theorem skewSymmetrizable_necessary (B : Matrix (Fin 3) (Fin 3) ℤ)
    (h : IsSkewSymmetrizable B) :
    B 0 1 * B 1 2 * B 2 0 = - (B 1 0 * B 2 1 * B 0 2) := by
  obtain ⟨d, hdpos, hd⟩ := h
  have hdpos' : ∀ i, (0 : ℤ) < d i := fun i => by exact_mod_cast hdpos i
  set D : ℤ := (d 0) * (d 1) * (d 2) with hDdef
  have hD : D ≠ 0 := by
    apply mul_ne_zero
    · apply mul_ne_zero
      · exact ne_of_gt (hdpos' 0)
      · exact ne_of_gt (hdpos' 1)
    · exact ne_of_gt (hdpos' 2)
  have hkey : D * (B 0 1 * B 1 2 * B 2 0) = D * (- (B 1 0 * B 2 1 * B 0 2)) := by
    have hX : D * (B 0 1 * B 1 2 * B 2 0) =
        ((d 0 : ℤ) * B 0 1) * ((d 1 : ℤ) * B 1 2) * ((d 2 : ℤ) * B 2 0) := by
      rw [hDdef]; ring
    have hY : D * (B 1 0 * B 2 1 * B 0 2) =
        ((d 1 : ℤ) * B 1 0) * ((d 2 : ℤ) * B 2 1) * ((d 0 : ℤ) * B 0 2) := by
      rw [hDdef]; ring
    have hs : D * (- (B 1 0 * B 2 1 * B 0 2)) = - (D * (B 1 0 * B 2 1 * B 0 2)) := by
      ring
    rw [hs, hX, hY, hd 0 1, hd 1 2, hd 2 0]
    ring
  exact mul_left_cancel₀ hD hkey

theorem rank3_not_skewSymmetrizable (α β γ : ℤ) (hα : 0 < α) (hβ : 0 < β)
    (hγ : 0 < γ) (h : α * β * γ ≠ 2) :
    ¬ IsSkewSymmetrizable (rank3Matrix α β γ) := by
  intro hsym
  have hnec := skewSymmetrizable_necessary (rank3Matrix α β γ) hsym
  simp [rank3Matrix] at hnec
  
  have habc : 0 < α * β * γ := by positivity
  have hprod : α * β * γ = 2 := by nlinarith [hnec]
  exact h hprod

end Cluster

set_option maxHeartbeats 1200000

namespace Cluster

open Matrix

def cMA (a b c d e f : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![0, a, -d; -e, 0, b; c, -f, 0]

def cval (B : Matrix (Fin 3) (Fin 3) ℤ) : Fin 3 → ℤ
  | 0 => |B 1 2 * B 2 1|
  | 1 => |B 0 2 * B 2 0|
  | 2 => |B 0 1 * B 1 0|

def rval (B : Matrix (Fin 3) (Fin 3) ℤ) : ℤ :=
  |B 0 1 * B 1 2 * B 2 0|

theorem cval_nonneg (B : Matrix (Fin 3) (Fin 3) ℤ) (i : Fin 3) : 0 ≤ cval B i := by
  fin_cases i <;> simp [cval] <;> positivity

theorem rval_nonneg (B : Matrix (Fin 3) (Fin 3) ℤ) : 0 ≤ rval B :=
  abs_nonneg _

def IsCyclical (B : Matrix (Fin 3) (Fin 3) ℤ) : Prop :=
  IsSignSkewSymmetric B ∧
    ((0 ≤ B 0 1 ∧ 0 ≤ B 1 2 ∧ 0 ≤ B 2 0) ∨
      (B 0 1 ≤ 0 ∧ B 1 2 ≤ 0 ∧ B 2 0 ≤ 0))

def IsIBiased (B : Matrix (Fin 3) (Fin 3) ℤ) (i : Fin 3) : Prop :=
  rval B > cval B i ∧ 2 * cval B i ≥ rval B ∧
    ∀ j : Fin 3, j ≠ i → rval B ≥ 2 * cval B j ∧ cval B j ≥ 6

theorem IsCyclical.isSignSkew {B : Matrix (Fin 3) (Fin 3) ℤ} (h : IsCyclical B) :
    IsSignSkewSymmetric B := h.1

theorem signSkew_of_patternA {B : Matrix (Fin 3) (Fin 3) ℤ}
    (h00 : B 0 0 = 0) (h11 : B 1 1 = 0) (h22 : B 2 2 = 0)
    (h01 : 0 < B 0 1) (h12 : 0 < B 1 2) (h20 : 0 < B 2 0)
    (h02 : B 0 2 < 0) (h10 : B 1 0 < 0) (h21 : B 2 1 < 0) :
    IsSignSkewSymmetric B := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact Or.inl ⟨h00, h00⟩
  · exact Or.inr (Or.inl ⟨h01, h10⟩)
  · exact Or.inr (Or.inr ⟨h02, h20⟩)
  · exact Or.inr (Or.inr ⟨h10, h01⟩)
  · exact Or.inl ⟨h11, h11⟩
  · exact Or.inr (Or.inl ⟨h12, h21⟩)
  · exact Or.inr (Or.inl ⟨h20, h02⟩)
  · exact Or.inr (Or.inr ⟨h21, h12⟩)
  · exact Or.inl ⟨h22, h22⟩

theorem signSkew_of_patternB {B : Matrix (Fin 3) (Fin 3) ℤ}
    (h00 : B 0 0 = 0) (h11 : B 1 1 = 0) (h22 : B 2 2 = 0)
    (h01 : B 0 1 < 0) (h12 : B 1 2 < 0) (h20 : B 2 0 < 0)
    (h02 : 0 < B 0 2) (h10 : 0 < B 1 0) (h21 : 0 < B 2 1) :
    IsSignSkewSymmetric B := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact Or.inl ⟨h00, h00⟩
  · exact Or.inr (Or.inr ⟨h01, h10⟩)
  · exact Or.inr (Or.inl ⟨h02, h20⟩)
  · exact Or.inr (Or.inl ⟨h10, h01⟩)
  · exact Or.inl ⟨h11, h11⟩
  · exact Or.inr (Or.inr ⟨h12, h21⟩)
  · exact Or.inr (Or.inr ⟨h20, h02⟩)
  · exact Or.inr (Or.inl ⟨h21, h12⟩)
  · exact Or.inl ⟨h22, h22⟩

theorem mutate_cMA_one (a b c d e f : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f) :
    mutate (cMA a b c d e f) 1 = !![0, -a, a*b - d; e, 0, -b; c - f*e, f, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mutate, cMA]
  · rw [mutCoeff_eq_zero_of_mul_nonpos (by nlinarith)]
  · rw [mutCoeff_of_nonneg ha hb]; ring
  · rw [mutCoeff_of_nonpos (by linarith) (by linarith)]; ring
  · rw [mutCoeff_eq_zero_of_mul_nonpos (by nlinarith)]

theorem caseA_j1 (a b c d e f : ℤ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (he : 0 < e) (hf : 0 < f)
    (h1 : a*b*c > b*f) (h2 : 2*(b*f) ≥ a*b*c) (h3 : a*b*c ≥ 2*(d*c))
    (h4 : d*c ≥ 6) (h5 : a*b*c ≥ 2*(a*e)) (h6 : a*e ≥ 6) :
    IsCyclical (mutate (cMA a b c d e f) 1) ∧
      IsIBiased (mutate (cMA a b c d e f) 1) 1 := by
  have ha' : 0 ≤ a := le_of_lt ha
  have hb' : 0 ≤ b := le_of_lt hb
  have hc' : 0 ≤ c := le_of_lt hc
  have hd' : 0 ≤ d := le_of_lt hd
  have he' : 0 ≤ e := le_of_lt he
  have hf' : 0 ≤ f := le_of_lt hf
  have hM := mutate_cMA_one a b c d e f ha' hb' hc' hd' he' hf'
  
  have hr12 : 12 ≤ a*b*c := by nlinarith [h3, h4]
  have hbf6 : 6 ≤ b*f := by nlinarith [h2, h3, h4]
  have h2d : 2*d ≤ a*b := by
    have h3' : (2*d) * c ≤ (a*b) * c := by nlinarith [h3]
    exact le_of_mul_le_mul_right h3' hc
  have h2e : 2*e ≤ b*c := by
    have h5' : (2*e) * a ≤ (b*c) * a := by nlinarith [h5]
    exact le_of_mul_le_mul_right h5' ha
  have hfe : 3*c ≤ f*e := by
    have h2' : b * (a*c) ≤ b * (2*f) := by nlinarith [h2]
    have h2'' : a*c ≤ 2*f := le_of_mul_le_mul_left h2' hb
    have hmul : (a*c) * e ≤ (2*f) * e := mul_le_mul_of_nonneg_right h2'' he'
    have h6' : 6 * c ≤ (a*e) * c := mul_le_mul_of_nonneg_right h6 hc'
    nlinarith [hmul, h6']
  have hdab : d < a*b := by nlinarith
  have hcfe : c < f*e := by nlinarith
  have hbfpos : 0 < b*f := by nlinarith
  
  have hcv0 : cval (mutate (cMA a b c d e f) 1) 0 = b*f := by
    rw [hM]
    rw [show cval (!![0, -a, a*b - d; e, 0, -b; c - f*e, f, 0] :
      Matrix (Fin 3) (Fin 3) ℤ) 0 = |(-b)*f| from rfl]
    rw [abs_of_nonpos (by nlinarith)]; ring
  have hcv1 : cval (mutate (cMA a b c d e f) 1) 1 = (a*b - d) * (f*e - c) := by
    rw [hM]
    rw [show cval (!![0, -a, a*b - d; e, 0, -b; c - f*e, f, 0] :
      Matrix (Fin 3) (Fin 3) ℤ) 1 = |(a*b - d)*(c - f*e)| from rfl]
    rw [abs_of_neg (by nlinarith)]; ring
  have hcv2 : cval (mutate (cMA a b c d e f) 1) 2 = a*e := by
    rw [hM]
    rw [show cval (!![0, -a, a*b - d; e, 0, -b; c - f*e, f, 0] :
      Matrix (Fin 3) (Fin 3) ℤ) 2 = |(-a)*e| from rfl]
    rw [abs_of_neg (by nlinarith)]; ring
  have hrv : rval (mutate (cMA a b c d e f) 1) = a*b*(f*e - c) := by
    rw [hM]
    rw [show rval (!![0, -a, a*b - d; e, 0, -b; c - f*e, f, 0] :
      Matrix (Fin 3) (Fin 3) ℤ) = |(-a)*(-b)*(c - f*e)| from rfl]
    rw [abs_of_neg (by nlinarith)]; ring
  have hrv2 : 2*(a*b*c) ≤ rval (mutate (cMA a b c d e f) 1) := by
    rw [hrv]; nlinarith
  constructor
  · 
    rw [hM]
    refine ⟨signSkew_of_patternB rfl rfl rfl ?_ ?_ ?_ ?_ ?_ ?_, Or.inr ⟨?_, ?_, ?_⟩⟩
    · simp; exact ha
    · simp; exact hb
    · simp; exact hcfe
    · simp; nlinarith
    · simp; exact he
    · simp; exact hf
    · simp; nlinarith
    · simp; nlinarith
    · simp; nlinarith
  · 
    refine ⟨?_, ?_, ?_⟩
    · rw [hrv, hcv1]; nlinarith
    · rw [hrv, hcv1]; nlinarith
    · intro j hj
      fin_cases j
      · change rval (mutate (cMA a b c d e f) 1) ≥ 2 * cval (mutate (cMA a b c d e f) 1) 0 ∧
          cval (mutate (cMA a b c d e f) 1) 0 ≥ 6
        rw [hcv0, hrv]; constructor
        · nlinarith [hrv2, h1]
        · exact hbf6
      · exact absurd rfl hj
      · change rval (mutate (cMA a b c d e f) 1) ≥ 2 * cval (mutate (cMA a b c d e f) 1) 2 ∧
          cval (mutate (cMA a b c d e f) 1) 2 ≥ 6
        rw [hcv2, hrv]; constructor
        · nlinarith [hrv2, h5]
        · exact h6

theorem mutate_cMA_two (a b c d e f : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f) :
    mutate (cMA a b c d e f) 2 = !![0, a - d*f, d; b*c - e, 0, -b; -c, f, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mutate, cMA]
  · rw [mutCoeff_eq_zero_of_mul_nonpos (by nlinarith)]
  · rw [mutCoeff_of_nonpos (by linarith) (by linarith)]; ring
  · rw [mutCoeff_of_nonneg hb hc]; ring
  · rw [mutCoeff_eq_zero_of_mul_nonpos (by nlinarith)]

theorem caseA_j2 (a b c d e f : ℤ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (he : 0 < e) (hf : 0 < f)
    (h1 : a*b*c > b*f) (h2 : 2*(b*f) ≥ a*b*c) (h3 : a*b*c ≥ 2*(d*c))
    (h4 : d*c ≥ 6) (h5 : a*b*c ≥ 2*(a*e)) (h6 : a*e ≥ 6) :
    IsCyclical (mutate (cMA a b c d e f) 2) ∧
      IsIBiased (mutate (cMA a b c d e f) 2) 2 := by
  have ha' : 0 ≤ a := le_of_lt ha
  have hb' : 0 ≤ b := le_of_lt hb
  have hc' : 0 ≤ c := le_of_lt hc
  have hd' : 0 ≤ d := le_of_lt hd
  have he' : 0 ≤ e := le_of_lt he
  have hf' : 0 ≤ f := le_of_lt hf
  have hM := mutate_cMA_two a b c d e f ha' hb' hc' hd' he' hf'
  have hr12 : 12 ≤ a*b*c := by nlinarith [h3, h4]
  have hbf6 : 6 ≤ b*f := by nlinarith [h2, h3, h4]
  have h2d : 2*d ≤ a*b := by
    have h3' : (2*d) * c ≤ (a*b) * c := by nlinarith [h3]
    exact le_of_mul_le_mul_right h3' hc
  have h2e : 2*e ≤ b*c := by
    have h5' : (2*e) * a ≤ (b*c) * a := by nlinarith [h5]
    exact le_of_mul_le_mul_right h5' ha
  have hdf : d*f > a := by
    
    have h4' : (a*c) ≤ 2*f := by
      have h2' : b * (a*c) ≤ b * (2*f) := by nlinarith [h2]
      exact le_of_mul_le_mul_left h2' hb
    nlinarith [h4', h4, hc, hd]
  have hbce : b*c > e := by nlinarith
  have hdc6 : 6 ≤ d*c := h4
  have hcv0 : cval (mutate (cMA a b c d e f) 2) 0 = b*f := by
    rw [hM]
    rw [show cval (!![0, a - d*f, d; b*c - e, 0, -b; -c, f, 0] :
      Matrix (Fin 3) (Fin 3) ℤ) 0 = |(-b)*f| from rfl]
    rw [abs_of_nonpos (by nlinarith)]; ring
  have hcv1 : cval (mutate (cMA a b c d e f) 2) 1 = d*c := by
    rw [hM]
    rw [show cval (!![0, a - d*f, d; b*c - e, 0, -b; -c, f, 0] :
      Matrix (Fin 3) (Fin 3) ℤ) 1 = |d*(-c)| from rfl]
    rw [abs_of_nonpos (by nlinarith)]; ring
  have hcv2 : cval (mutate (cMA a b c d e f) 2) 2 = (d*f - a) * (b*c - e) := by
    rw [hM]
    rw [show cval (!![0, a - d*f, d; b*c - e, 0, -b; -c, f, 0] :
      Matrix (Fin 3) (Fin 3) ℤ) 2 = |(a - d*f)*(b*c - e)| from rfl]
    rw [abs_of_neg (by nlinarith)]; ring
  have hrv : rval (mutate (cMA a b c d e f) 2) = b*c*(d*f - a) := by
    rw [hM]
    rw [show rval (!![0, a - d*f, d; b*c - e, 0, -b; -c, f, 0] :
      Matrix (Fin 3) (Fin 3) ℤ) = |(a - d*f)*(-b)*(-c)| from rfl]
    rw [abs_of_neg (by nlinarith)]; ring
  have hrv2 : 2*(a*b*c) ≤ rval (mutate (cMA a b c d e f) 2) := by
    rw [hrv]; nlinarith
  constructor
  · rw [hM]
    refine ⟨signSkew_of_patternB rfl rfl rfl ?_ ?_ ?_ ?_ ?_ ?_, Or.inr ⟨?_, ?_, ?_⟩⟩
    · simp; nlinarith
    · simp; exact hb
    · simp; exact hc
    · simp; exact hd
    · simp; nlinarith
    · simp; exact hf
    · simp; nlinarith
    · simp; nlinarith
    · simp; nlinarith
  · refine ⟨?_, ?_, ?_⟩
    · rw [hrv, hcv2]; nlinarith
    · rw [hrv, hcv2]; nlinarith
    · intro j hj
      fin_cases j
      · change rval (mutate (cMA a b c d e f) 2) ≥ 2 * cval (mutate (cMA a b c d e f) 2) 0 ∧
          cval (mutate (cMA a b c d e f) 2) 0 ≥ 6
        rw [hcv0, hrv]; constructor
        · nlinarith [hrv2, h1]
        · exact hbf6
      · change rval (mutate (cMA a b c d e f) 2) ≥ 2 * cval (mutate (cMA a b c d e f) 2) 1 ∧
          cval (mutate (cMA a b c d e f) 2) 1 ≥ 6
        rw [hcv1, hrv]; constructor
        · nlinarith [hrv2, h3]
        · exact hdc6
      · exact absurd rfl hj

def rhoFun (i : Fin 3) : Fin 3 := if i = 0 then 1 else if i = 1 then 2 else 0

def rho2Fun (i : Fin 3) : Fin 3 := if i = 0 then 2 else if i = 1 then 0 else 1

theorem rhoFun_left_inv : Function.LeftInverse rho2Fun rhoFun := by
  intro i; fin_cases i <;> simp [rhoFun, rho2Fun]

theorem rhoFun_right_inv : Function.RightInverse rho2Fun rhoFun := by
  intro i; fin_cases i <;> simp [rhoFun, rho2Fun]

def rho : Equiv.Perm (Fin 3) where
  toFun := rhoFun
  invFun := rho2Fun
  left_inv := rhoFun_left_inv
  right_inv := rhoFun_right_inv

def rho2 : Equiv.Perm (Fin 3) := rho.symm

theorem rho_apply_zero : rho 0 = 1 := by simp [rho, rhoFun]
theorem rho_apply_one : rho 1 = 2 := by simp [rho, rhoFun]
theorem rho_apply_two : rho 2 = 0 := by simp [rho, rhoFun]

theorem rho2_apply_zero : rho2 0 = 2 := by simp [rho2, rho, rho2Fun]
theorem rho2_apply_one : rho2 1 = 0 := by simp [rho2, rho, rho2Fun]
theorem rho2_apply_two : rho2 2 = 1 := by simp [rho2, rho, rho2Fun]

theorem rho_mul_rho : rho * rho = rho2 := by
  apply Equiv.ext; intro i
  fin_cases i <;> simp [rho, rho2, rhoFun, rho2Fun]

def permM (σ : Equiv.Perm (Fin 3)) (B : Matrix (Fin 3) (Fin 3) ℤ) :
    Matrix (Fin 3) (Fin 3) ℤ :=
  fun i j => B (σ i) (σ j)

theorem permM_refl (B : Matrix (Fin 3) (Fin 3) ℤ) : permM (Equiv.refl _) B = B := rfl

theorem permM_permM (σ τ : Equiv.Perm (Fin 3)) (B : Matrix (Fin 3) (Fin 3) ℤ) :
    permM σ (permM τ B) = permM (τ * σ) B := rfl

theorem permM_neg (σ : Equiv.Perm (Fin 3)) (B : Matrix (Fin 3) (Fin 3) ℤ) :
    permM σ (-B) = - permM σ B := rfl

theorem permM_mutate (σ : Equiv.Perm (Fin 3)) (B : Matrix (Fin 3) (Fin 3) ℤ)
    (j : Fin 3) : permM σ (mutate B j) = mutate (permM σ B) (σ.symm j) := by
  ext i ii
  have h1 : σ i = j ↔ i = σ.symm j := by
    constructor
    · intro h; rw [← h]; simp
    · intro h; rw [h]; simp
  have h2 : σ ii = j ↔ ii = σ.symm j := by
    constructor
    · intro h; rw [← h]; simp
    · intro h; rw [h]; simp
  by_cases hi : i = σ.symm j
  · have hi' : σ i = j := h1.mpr hi
    simp only [permM, mutate]
    rw [if_pos (Or.inl hi'), if_pos (Or.inl hi)]
  · by_cases hii : ii = σ.symm j
    · have hii' : σ ii = j := h2.mpr hii
      simp only [permM, mutate]
      rw [if_pos (Or.inr hii'), if_pos (Or.inr hii)]
    · have hi' : σ i ≠ j := fun h => hi (h1.mp h)
      have hii' : σ ii ≠ j := fun h => hii (h2.mp h)
      simp only [permM, mutate]
      rw [if_neg (by push_neg; exact ⟨hi', hii'⟩), if_neg (by push_neg; exact ⟨hi, hii⟩)]
      simp

theorem isSignSkewSymmetric_permM_iff (σ : Equiv.Perm (Fin 3))
    (B : Matrix (Fin 3) (Fin 3) ℤ) :
    IsSignSkewSymmetric (permM σ B) ↔ IsSignSkewSymmetric B := by
  constructor
  · intro h i j
    have := h (σ.symm i) (σ.symm j)
    simpa [permM] using this
  · intro h i j
    have := h (σ i) (σ j)
    simpa [permM] using this

theorem permM_rho_apply_zero_one (B : Matrix (Fin 3) (Fin 3) ℤ) :
    (permM rho B) 0 1 = B 1 2 := by simp [permM, rho, rhoFun]
theorem permM_rho_apply_one_two (B : Matrix (Fin 3) (Fin 3) ℤ) :
    (permM rho B) 1 2 = B 2 0 := by simp [permM, rho, rhoFun]
theorem permM_rho_apply_two_zero (B : Matrix (Fin 3) (Fin 3) ℤ) :
    (permM rho B) 2 0 = B 0 1 := by simp [permM, rho, rhoFun]

theorem permM_rho2_apply_zero_one (B : Matrix (Fin 3) (Fin 3) ℤ) :
    (permM rho2 B) 0 1 = B 2 0 := by simp [permM, rho2, rho, rho2Fun]
theorem permM_rho2_apply_one_two (B : Matrix (Fin 3) (Fin 3) ℤ) :
    (permM rho2 B) 1 2 = B 0 1 := by simp [permM, rho2, rho, rho2Fun]
theorem permM_rho2_apply_two_zero (B : Matrix (Fin 3) (Fin 3) ℤ) :
    (permM rho2 B) 2 0 = B 1 2 := by simp [permM, rho2, rho, rho2Fun]

theorem cyclicalPattern_permM_rho_iff (B : Matrix (Fin 3) (Fin 3) ℤ) :
    ((0 ≤ (permM rho B) 0 1 ∧ 0 ≤ (permM rho B) 1 2 ∧ 0 ≤ (permM rho B) 2 0) ∨
      ((permM rho B) 0 1 ≤ 0 ∧ (permM rho B) 1 2 ≤ 0 ∧ (permM rho B) 2 0 ≤ 0)) ↔
    ((0 ≤ B 0 1 ∧ 0 ≤ B 1 2 ∧ 0 ≤ B 2 0) ∨
      (B 0 1 ≤ 0 ∧ B 1 2 ≤ 0 ∧ B 2 0 ≤ 0)) := by
  rw [permM_rho_apply_zero_one, permM_rho_apply_one_two, permM_rho_apply_two_zero]
  constructor
  · rintro (⟨a,b,c⟩ | ⟨a,b,c⟩)
    · exact Or.inl ⟨c, a, b⟩
    · exact Or.inr ⟨c, a, b⟩
  · rintro (⟨a,b,c⟩ | ⟨a,b,c⟩)
    · exact Or.inl ⟨b, c, a⟩
    · exact Or.inr ⟨b, c, a⟩

theorem cyclicalPattern_permM_rho2_iff (B : Matrix (Fin 3) (Fin 3) ℤ) :
    ((0 ≤ (permM rho2 B) 0 1 ∧ 0 ≤ (permM rho2 B) 1 2 ∧ 0 ≤ (permM rho2 B) 2 0) ∨
      ((permM rho2 B) 0 1 ≤ 0 ∧ (permM rho2 B) 1 2 ≤ 0 ∧ (permM rho2 B) 2 0 ≤ 0)) ↔
    ((0 ≤ B 0 1 ∧ 0 ≤ B 1 2 ∧ 0 ≤ B 2 0) ∨
      (B 0 1 ≤ 0 ∧ B 1 2 ≤ 0 ∧ B 2 0 ≤ 0)) := by
  rw [permM_rho2_apply_zero_one, permM_rho2_apply_one_two, permM_rho2_apply_two_zero]
  constructor
  · rintro (⟨a,b,c⟩ | ⟨a,b,c⟩)
    · exact Or.inl ⟨b, c, a⟩
    · exact Or.inr ⟨b, c, a⟩
  · rintro (⟨a,b,c⟩ | ⟨a,b,c⟩)
    · exact Or.inl ⟨c, a, b⟩
    · exact Or.inr ⟨c, a, b⟩

theorem isCyclical_permM_rho_iff (B : Matrix (Fin 3) (Fin 3) ℤ) :
    IsCyclical (permM rho B) ↔ IsCyclical B := by
  constructor
  · rintro ⟨hsk, hpat⟩
    exact ⟨(isSignSkewSymmetric_permM_iff rho B).mp hsk,
      (cyclicalPattern_permM_rho_iff B).mp hpat⟩
  · rintro ⟨hsk, hpat⟩
    exact ⟨(isSignSkewSymmetric_permM_iff rho B).mpr hsk,
      (cyclicalPattern_permM_rho_iff B).mpr hpat⟩

theorem isCyclical_permM_rho2_iff (B : Matrix (Fin 3) (Fin 3) ℤ) :
    IsCyclical (permM rho2 B) ↔ IsCyclical B := by
  constructor
  · rintro ⟨hsk, hpat⟩
    exact ⟨(isSignSkewSymmetric_permM_iff rho2 B).mp hsk,
      (cyclicalPattern_permM_rho2_iff B).mp hpat⟩
  · rintro ⟨hsk, hpat⟩
    exact ⟨(isSignSkewSymmetric_permM_iff rho2 B).mpr hsk,
      (cyclicalPattern_permM_rho2_iff B).mpr hpat⟩

theorem cval_permM_rho (B : Matrix (Fin 3) (Fin 3) ℤ) (k : Fin 3) :
    cval (permM rho B) k = cval B (rho k) := by
  fin_cases k
  · show |B 2 0 * B 0 2| = |B 0 2 * B 2 0|
    rw [mul_comm]
  · show |B 1 0 * B 0 1| = |B 0 1 * B 1 0|
    rw [mul_comm]
  · show |B 1 2 * B 2 1| = |B 1 2 * B 2 1|
    rfl

theorem rval_permM_rho (B : Matrix (Fin 3) (Fin 3) ℤ) :
    rval (permM rho B) = rval B := by
  show |B 1 2 * B 2 0 * B 0 1| = |B 0 1 * B 1 2 * B 2 0|
  rw [show B 1 2 * B 2 0 * B 0 1 = B 0 1 * B 1 2 * B 2 0 by ring]

theorem cval_permM_rho2 (B : Matrix (Fin 3) (Fin 3) ℤ) (k : Fin 3) :
    cval (permM rho2 B) k = cval B (rho2 k) := by
  fin_cases k
  · change cval (permM rho2 B) 0 = cval B (rho2 0)
    rw [rho2_apply_zero]
    show |B 0 1 * B 1 0| = |B 0 1 * B 1 0|
    rfl
  · change cval (permM rho2 B) 1 = cval B (rho2 1)
    rw [rho2_apply_one]
    show |B 2 1 * B 1 2| = |B 1 2 * B 2 1|
    rw [mul_comm]
  · change cval (permM rho2 B) 2 = cval B (rho2 2)
    rw [rho2_apply_two]
    show |B 2 0 * B 0 2| = |B 0 2 * B 2 0|
    rw [mul_comm]

theorem rval_permM_rho2 (B : Matrix (Fin 3) (Fin 3) ℤ) :
    rval (permM rho2 B) = rval B := by
  show |B 2 0 * B 0 1 * B 1 2| = |B 0 1 * B 1 2 * B 2 0|
  rw [show B 2 0 * B 0 1 * B 1 2 = B 0 1 * B 1 2 * B 2 0 by ring]

theorem isIBiased_permM_rho_iff (B : Matrix (Fin 3) (Fin 3) ℤ) (m : Fin 3) :
    IsIBiased (permM rho B) m ↔ IsIBiased B (rho m) := by
  unfold IsIBiased
  rw [rval_permM_rho]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · simpa [cval_permM_rho, rho_apply_zero] using h1
    · simpa [cval_permM_rho, rho_apply_zero] using h2
    · intro j' hj'
      have hs : rho m ≠ j' := fun h => hj' h.symm
      have hj : rho.symm j' ≠ m := by
        intro h; exact hj' (by rw [← h]; simp)
      have h3' := h3 (rho.symm j') hj
      have e1 : cval (permM rho B) (rho.symm j') = cval B j' := by
        rw [cval_permM_rho, Equiv.apply_symm_apply]
      constructor
      · simpa [e1] using h3'.1
      · simpa [e1] using h3'.2
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · simpa [cval_permM_rho] using h1
    · simpa [cval_permM_rho] using h2
    · intro j hj
      have hj' : rho j ≠ rho m := fun h => hj (rho.injective h)
      have h3' := h3 (rho j) hj'
      have e1 : cval (permM rho B) j = cval B (rho j) := cval_permM_rho B j
      constructor
      · simpa [e1] using h3'.1
      · simpa [e1] using h3'.2

theorem isIBiased_permM_rho2_iff (B : Matrix (Fin 3) (Fin 3) ℤ) (m : Fin 3) :
    IsIBiased (permM rho2 B) m ↔ IsIBiased B (rho2 m) := by
  unfold IsIBiased
  rw [rval_permM_rho2]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · simpa [cval_permM_rho2, rho2_apply_zero] using h1
    · simpa [cval_permM_rho2, rho2_apply_zero] using h2
    · intro j' hj'
      have hj : rho2.symm j' ≠ m := by
        intro h; exact hj' (by rw [← h]; simp)
      have h3' := h3 (rho2.symm j') hj
      have e1 : cval (permM rho2 B) (rho2.symm j') = cval B j' := by
        rw [cval_permM_rho2, Equiv.apply_symm_apply]
      constructor
      · simpa [e1] using h3'.1
      · simpa [e1] using h3'.2
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · simpa [cval_permM_rho2] using h1
    · simpa [cval_permM_rho2] using h2
    · intro j hj
      have hj' : rho2 j ≠ rho2 m := fun h => hj (rho2.injective h)
      have h3' := h3 (rho2 j) hj'
      have e1 : cval (permM rho2 B) j = cval B (rho2 j) := cval_permM_rho2 B j
      constructor
      · simpa [e1] using h3'.1
      · simpa [e1] using h3'.2

theorem cval_neg (B : Matrix (Fin 3) (Fin 3) ℤ) (k : Fin 3) : cval (-B) k = cval B k := by
  fin_cases k
  · show |(-B) 1 2 * (-B) 2 1| = |B 1 2 * B 2 1|
    rw [show (-B) 1 2 * (-B) 2 1 = B 1 2 * B 2 1 by rw [Matrix.neg_apply, Matrix.neg_apply]; ring]
  · show |(-B) 0 2 * (-B) 2 0| = |B 0 2 * B 2 0|
    rw [show (-B) 0 2 * (-B) 2 0 = B 0 2 * B 2 0 by rw [Matrix.neg_apply, Matrix.neg_apply]; ring]
  · show |(-B) 0 1 * (-B) 1 0| = |B 0 1 * B 1 0|
    rw [show (-B) 0 1 * (-B) 1 0 = B 0 1 * B 1 0 by rw [Matrix.neg_apply, Matrix.neg_apply]; ring]

theorem rval_neg (B : Matrix (Fin 3) (Fin 3) ℤ) : rval (-B) = rval B := by
  show |(-B) 0 1 * (-B) 1 2 * (-B) 2 0| = |B 0 1 * B 1 2 * B 2 0|
  rw [show (-B) 0 1 * (-B) 1 2 * (-B) 2 0 = -(B 0 1 * B 1 2 * B 2 0) by
    rw [Matrix.neg_apply, Matrix.neg_apply, Matrix.neg_apply]; ring,
    abs_neg]

theorem isSignSkewSymmetric_neg_iff (B : Matrix (Fin 3) (Fin 3) ℤ) :
    IsSignSkewSymmetric (-B) ↔ IsSignSkewSymmetric B := by
  constructor
  · intro h i j
    have := h i j
    simp only [Matrix.neg_apply, neg_eq_zero, neg_pos, neg_lt_zero] at this
    rcases this with h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inr h1)
    · exact Or.inr (Or.inl h1)
  · intro h i j
    have := h i j
    rcases this with h1 | h1 | h1
    · exact Or.inl ⟨by simp [h1.1], by simp [h1.2]⟩
    · exact Or.inr (Or.inr ⟨by simp [h1.1], by simp [h1.2]⟩)
    · exact Or.inr (Or.inl ⟨by simp [h1.1], by simp [h1.2]⟩)

theorem cyclicalPattern_neg_iff (B : Matrix (Fin 3) (Fin 3) ℤ) :
    ((0 ≤ (-B) 0 1 ∧ 0 ≤ (-B) 1 2 ∧ 0 ≤ (-B) 2 0) ∨
      ((-B) 0 1 ≤ 0 ∧ (-B) 1 2 ≤ 0 ∧ (-B) 2 0 ≤ 0)) ↔
    ((0 ≤ B 0 1 ∧ 0 ≤ B 1 2 ∧ 0 ≤ B 2 0) ∨
      (B 0 1 ≤ 0 ∧ B 1 2 ≤ 0 ∧ B 2 0 ≤ 0)) := by
  simp only [Matrix.neg_apply, neg_nonneg, neg_nonpos]
  constructor
  · rintro (h | h)
    · exact Or.inr h
    · exact Or.inl h
  · rintro (h | h)
    · exact Or.inr h
    · exact Or.inl h

theorem isCyclical_neg_iff (B : Matrix (Fin 3) (Fin 3) ℤ) :
    IsCyclical (-B) ↔ IsCyclical B := by
  constructor
  · rintro ⟨hsk, hpat⟩
    exact ⟨(isSignSkewSymmetric_neg_iff B).mp hsk, (cyclicalPattern_neg_iff B).mp hpat⟩
  · rintro ⟨hsk, hpat⟩
    exact ⟨(isSignSkewSymmetric_neg_iff B).mpr hsk, (cyclicalPattern_neg_iff B).mpr hpat⟩

theorem isIBiased_neg_iff (B : Matrix (Fin 3) (Fin 3) ℤ) (i : Fin 3) :
    IsIBiased (-B) i ↔ IsIBiased B i := by
  unfold IsIBiased
  rw [rval_neg]
  constructor <;> intro h <;>
    refine ⟨?_, ?_, ?_⟩
  · simpa [cval_neg] using h.1
  · simpa [cval_neg] using h.2.1
  · intro j hj
    have := h.2.2 j hj
    constructor
    · simpa [cval_neg] using this.1
    · simpa [cval_neg] using this.2
  · simpa [cval_neg] using h.1
  · simpa [cval_neg] using h.2.1
  · intro j hj
    have := h.2.2 j hj
    constructor
    · simpa [cval_neg] using this.1
    · simpa [cval_neg] using this.2

theorem mutate_neg (B : Matrix (Fin 3) (Fin 3) ℤ) (k : Fin 3) :
    mutate (-B) k = - mutate B k := by
  ext i j
  by_cases h : i = k ∨ j = k
  · simp [mutate, h]
  · simp only [mutate, h, if_false, Matrix.neg_apply]
    rw [mutCoeff_neg_neg]
    ring

theorem eq_cMA (B : Matrix (Fin 3) (Fin 3) ℤ)
    (h00 : B 0 0 = 0) (h11 : B 1 1 = 0) (h22 : B 2 2 = 0) :
    B = cMA (B 0 1) (B 1 2) (B 2 0) (-B 0 2) (-B 1 0) (-B 2 1) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cMA] <;> try ring
  · exact h00
  · exact h11
  · exact h22

theorem cval_cMA_zero (a b c d e f : ℤ) (hb : 0 ≤ b) (hf : 0 ≤ f) :
    cval (cMA a b c d e f) 0 = b*f := by
  show |b * (-f)| = b*f
  rw [abs_of_nonpos (by nlinarith)]; ring

theorem cval_cMA_one (a b c d e f : ℤ) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    cval (cMA a b c d e f) 1 = d*c := by
  show |(-d) * c| = d*c
  rw [abs_of_nonpos (by nlinarith)]; ring

theorem cval_cMA_two (a b c d e f : ℤ) (ha : 0 ≤ a) (he : 0 ≤ e) :
    cval (cMA a b c d e f) 2 = a*e := by
  show |a * (-e)| = a*e
  rw [abs_of_nonpos (by nlinarith)]; ring

theorem rval_cMA (a b c d e f : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    rval (cMA a b c d e f) = a*b*c := by
  show |a * b * c| = a*b*c
  rw [abs_of_nonneg (by positivity)]

theorem bias_cMA_zero (a b c d e f : ℤ) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hc0 : 0 ≤ c)
    (hd0 : 0 ≤ d) (he0 : 0 ≤ e) (hf0 : 0 ≤ f)
    (h : IsIBiased (cMA a b c d e f) 0) :
    (0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 0 < e ∧ 0 < f) ∧
      (a*b*c > b*f ∧ 2*(b*f) ≥ a*b*c ∧ a*b*c ≥ 2*(d*c) ∧ d*c ≥ 6 ∧
        a*b*c ≥ 2*(a*e) ∧ a*e ≥ 6) := by
  obtain ⟨h1raw, h2raw, hrest⟩ := h
  have hr : rval (cMA a b c d e f) = a*b*c := rval_cMA a b c d e f ha0 hb0 hc0
  have hc0v : cval (cMA a b c d e f) 0 = b*f := cval_cMA_zero a b c d e f hb0 hf0
  have hc1v : cval (cMA a b c d e f) 1 = d*c := cval_cMA_one a b c d e f hc0 hd0
  have hc2v : cval (cMA a b c d e f) 2 = a*e := cval_cMA_two a b c d e f ha0 he0
  have h1 : a*b*c > b*f := by rw [hr, hc0v] at h1raw; exact h1raw
  have h2 : 2*(b*f) ≥ a*b*c := by rw [hr, hc0v] at h2raw; exact h2raw
  have h3 := (hrest 1 (by decide)).1
  rw [hr, hc1v] at h3
  have h4 : d*c ≥ 6 := by
    have := (hrest 1 (by decide)).2
    rwa [hc1v] at this
  have h5 := (hrest 2 (by decide)).1
  rw [hr, hc2v] at h5
  have h6 : a*e ≥ 6 := by
    have := (hrest 2 (by decide)).2
    rwa [hc2v] at this
  have habc12 : 12 ≤ a*b*c := by nlinarith
  have hbf6 : 6 ≤ b*f := by nlinarith
  have hcpos : 0 < c := by
    have hp : (0:ℤ) < d*c := by linarith
    rcases mul_pos_iff.mp hp with ⟨_, hc⟩ | ⟨hd, hc⟩
    · exact hc
    · linarith
  have hdpos : 0 < d := by
    have hp : (0:ℤ) < d*c := by linarith
    rcases mul_pos_iff.mp hp with ⟨hd, _⟩ | ⟨hd, _⟩
    · exact hd
    · linarith
  have hapos : 0 < a := by
    have hp : (0:ℤ) < a*e := by linarith
    rcases mul_pos_iff.mp hp with ⟨ha, _⟩ | ⟨ha, _⟩
    · exact ha
    · linarith
  have hepos : 0 < e := by
    have hp : (0:ℤ) < a*e := by linarith
    rcases mul_pos_iff.mp hp with ⟨_, he⟩ | ⟨_, he⟩
    · exact he
    · linarith
  have hbpos : 0 < b := by
    have hp : (0:ℤ) < b*f := by linarith
    rcases mul_pos_iff.mp hp with ⟨hb, _⟩ | ⟨hb, _⟩
    · exact hb
    · linarith
  have hfpos : 0 < f := by
    have hp : (0:ℤ) < b*f := by linarith
    rcases mul_pos_iff.mp hp with ⟨_, hf⟩ | ⟨_, hf⟩
    · exact hf
    · linarith
  exact ⟨⟨hapos, hbpos, hcpos, hdpos, hepos, hfpos⟩,
    ⟨h1, h2, h3, h4, h5, h6⟩⟩

theorem caseZero_patternA (B : Matrix (Fin 3) (Fin 3) ℤ) (hcyc : IsCyclical B)
    (hA : 0 ≤ B 0 1 ∧ 0 ≤ B 1 2 ∧ 0 ≤ B 2 0) (hbias : IsIBiased B 0)
    (k : Fin 3) (hk : k ≠ 0) :
    IsCyclical (mutate B k) ∧ IsIBiased (mutate B k) k := by
  set a : ℤ := B 0 1 with ha
  set b : ℤ := B 1 2 with hb
  set c : ℤ := B 2 0 with hc
  set d : ℤ := -B 0 2 with hd
  set e : ℤ := -B 1 0 with he
  set f : ℤ := -B 2 1 with hf
  have hdiag0 : B 0 0 = 0 := hcyc.1.diag 0
  have hdiag1 : B 1 1 = 0 := hcyc.1.diag 1
  have hdiag2 : B 2 2 = 0 := hcyc.1.diag 2
  have hB : B = cMA a b c d e f := by
    rw [eq_cMA B hdiag0 hdiag1 hdiag2]
  have ha0 : 0 ≤ a := by rw [ha]; exact hA.1
  have hb0 : 0 ≤ b := by rw [hb]; exact hA.2.1
  have hc0 : 0 ≤ c := by rw [hc]; exact hA.2.2
  have hB02 : B 0 2 = -d := by
    rw [hd]; ring
  have hB20 : B 2 0 = c := by
    rw [hc]
  have hB10 : B 1 0 = -e := by
    rw [he]; ring
  have hB01 : B 0 1 = a := by
    rw [ha]
  have hB21 : B 2 1 = -f := by
    rw [hf]; ring
  have hB12 : B 1 2 = b := by
    rw [hb]
  have hd0 : 0 ≤ d := by
    have hsk := hcyc.1 0 2
    rw [hB02, hB20] at hsk
    rcases hsk with ⟨h1, _⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · linarith
    · linarith
    · linarith
  have he0 : 0 ≤ e := by
    have hsk := hcyc.1 1 0
    rw [hB10, hB01] at hsk
    rcases hsk with ⟨h1, _⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · linarith
    · linarith
    · linarith
  have hf0 : 0 ≤ f := by
    have hsk := hcyc.1 2 1
    rw [hB21, hB12] at hsk
    rcases hsk with ⟨h1, _⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · linarith
    · linarith
    · linarith
  have hbias' : IsIBiased (cMA a b c d e f) 0 := by
    rw [← hB]; exact hbias
  obtain ⟨⟨haP, hbP, hcP, hdP, heP, hfP⟩, ⟨h1, h2, h3, h4, h5, h6⟩⟩ :=
    bias_cMA_zero a b c d e f ha0 hb0 hc0 hd0 he0 hf0 hbias'
  fin_cases k
  · exact absurd rfl hk
  · rw [hB]
    exact caseA_j1 a b c d e f haP hbP hcP hdP heP hfP h1 h2 h3 h4 h5 h6
  · rw [hB]
    exact caseA_j2 a b c d e f haP hbP hcP hdP heP hfP h1 h2 h3 h4 h5 h6

theorem caseZero (B : Matrix (Fin 3) (Fin 3) ℤ) (hcyc : IsCyclical B)
    (hbias : IsIBiased B 0) (k : Fin 3) (hk : k ≠ 0) :
    IsCyclical (mutate B k) ∧ IsIBiased (mutate B k) k := by
  obtain ⟨hsk, hpat⟩ := hcyc
  rcases hpat with hA | hBpat
  · exact caseZero_patternA B ⟨hsk, Or.inl hA⟩ hA hbias k hk
  · have hcycNeg : IsCyclical (-B) := (isCyclical_neg_iff B).mpr ⟨hsk, Or.inr hBpat⟩
    have hpatNegA : 0 ≤ (-B) 0 1 ∧ 0 ≤ (-B) 1 2 ∧ 0 ≤ (-B) 2 0 := by
      simp only [Matrix.neg_apply]
      exact ⟨by linarith [hBpat.1], by linarith [hBpat.2.1], by linarith [hBpat.2.2]⟩
    have hbiasNeg : IsIBiased (-B) 0 := (isIBiased_neg_iff B 0).mpr hbias
    obtain ⟨hc1, hb1⟩ := caseZero_patternA (-B) hcycNeg hpatNegA hbiasNeg k hk
    rw [mutate_neg] at hc1 hb1
    exact ⟨(isCyclical_neg_iff (mutate B k)).mp hc1,
      (isIBiased_neg_iff (mutate B k) k).mp hb1⟩

theorem lemma48_of_patternA (B : Matrix (Fin 3) (Fin 3) ℤ) (hcyc : IsCyclical B)
    (hA : 0 ≤ B 0 1 ∧ 0 ≤ B 1 2 ∧ 0 ≤ B 2 0) (i j : Fin 3)
    (hbias : IsIBiased B i) (hij : j ≠ i) :
    IsCyclical (mutate B j) ∧ IsIBiased (mutate B j) j := by
  fin_cases i
  · exact caseZero B hcyc hbias j (by simpa using hij)
  · have hcycC : IsCyclical (permM rho B) := (isCyclical_permM_rho_iff B).mpr hcyc
    have hpatC : 0 ≤ (permM rho B) 0 1 ∧ 0 ≤ (permM rho B) 1 2 ∧ 0 ≤ (permM rho B) 2 0 := by
      rw [permM_rho_apply_zero_one, permM_rho_apply_one_two, permM_rho_apply_two_zero]
      exact ⟨hA.2.1, hA.2.2, hA.1⟩
    have hbiasC : IsIBiased (permM rho B) 0 :=
      (isIBiased_permM_rho_iff B 0).mpr (by simpa [rho_apply_zero] using hbias)
    have hk : rho.symm j ≠ 0 := by
      intro h
      have hj : j = 1 := by
        have e : j = rho (rho.symm j) := by simp
        rw [e, h, rho_apply_zero]
      exact hij hj
    obtain ⟨hc1, hb1⟩ := caseZero (permM rho B) hcycC hbiasC (rho.symm j) hk
    have hm : permM rho (mutate B j) = mutate (permM rho B) (rho.symm j) :=
      permM_mutate rho B j
    rw [← hm] at hc1 hb1
    refine ⟨(isCyclical_permM_rho_iff (mutate B j)).mp hc1, ?_⟩
    have := (isIBiased_permM_rho_iff (mutate B j) (rho.symm j)).mp hb1
    simpa using this
  · have hcycC : IsCyclical (permM rho2 B) := (isCyclical_permM_rho2_iff B).mpr hcyc
    have hpatC : 0 ≤ (permM rho2 B) 0 1 ∧ 0 ≤ (permM rho2 B) 1 2 ∧ 0 ≤ (permM rho2 B) 2 0 := by
      rw [permM_rho2_apply_zero_one, permM_rho2_apply_one_two, permM_rho2_apply_two_zero]
      exact ⟨hA.2.2, hA.1, hA.2.1⟩
    have hbiasC : IsIBiased (permM rho2 B) 0 :=
      (isIBiased_permM_rho2_iff B 0).mpr (by simpa [rho2_apply_zero] using hbias)
    have hk : rho2.symm j ≠ 0 := by
      intro h
      have hj : j = 2 := by
        have e : j = rho2 (rho2.symm j) := by simp
        rw [e, h, rho2_apply_zero]
      exact hij hj
    obtain ⟨hc1, hb1⟩ := caseZero (permM rho2 B) hcycC hbiasC (rho2.symm j) hk
    have hm : permM rho2 (mutate B j) = mutate (permM rho2 B) (rho2.symm j) :=
      permM_mutate rho2 B j
    rw [← hm] at hc1 hb1
    refine ⟨(isCyclical_permM_rho2_iff (mutate B j)).mp hc1, ?_⟩
    have := (isIBiased_permM_rho2_iff (mutate B j) (rho2.symm j)).mp hb1
    simpa using this

theorem lemma48 (B : Matrix (Fin 3) (Fin 3) ℤ) (i j : Fin 3)
    (hcyc : IsCyclical B) (hbias : IsIBiased B i) (hij : j ≠ i) :
    IsCyclical (mutate B j) ∧ IsIBiased (mutate B j) j := by
  obtain ⟨hsk, hpat⟩ := hcyc
  rcases hpat with hA | hBpat
  · exact lemma48_of_patternA B ⟨hsk, Or.inl hA⟩ hA i j hbias hij
  · have hcycNeg : IsCyclical (-B) := (isCyclical_neg_iff B).mpr ⟨hsk, Or.inr hBpat⟩
    have hpatNegA : 0 ≤ (-B) 0 1 ∧ 0 ≤ (-B) 1 2 ∧ 0 ≤ (-B) 2 0 := by
      simp only [Matrix.neg_apply]
      exact ⟨by linarith [hBpat.1], by linarith [hBpat.2.1], by linarith [hBpat.2.2]⟩
    have hbiasNeg : IsIBiased (-B) i := (isIBiased_neg_iff B i).mpr hbias
    obtain ⟨hc1, hb1⟩ := lemma48_of_patternA (-B) hcycNeg hpatNegA i j hbiasNeg hij
    rw [mutate_neg] at hc1 hb1
    exact ⟨(isCyclical_neg_iff (mutate B j)).mp hc1,
      (isIBiased_neg_iff (mutate B j) j).mp hb1⟩

def IsReduced : List (Fin 3) → Prop
  | [] => True
  | [_] => True
  | a :: b :: l => a ≠ b ∧ IsReduced (b :: l)

theorem isReduced_cons_iff {h : Fin 3} {t : List (Fin 3)} :
    IsReduced (h :: t) ↔ (∀ x t', t = x :: t' → x ≠ h) ∧ IsReduced t := by
  cases t with
  | nil => simp [IsReduced]
  | cons x t' =>
    constructor
    · intro hred
      exact ⟨fun a b hab => by
        have ha : a = x := ((List.cons.inj hab).1).symm
        rw [ha]
        exact (hred.1).symm, hred.2⟩
    · rintro ⟨hhead, hred'⟩
      exact ⟨(hhead x t' rfl).symm, hred'⟩

theorem family_step :
    ∀ (M : Matrix (Fin 3) (Fin 3) ℤ) (k : Fin 3), IsCyclical M → IsIBiased M k →
    ∀ t : List (Fin 3), IsReduced t → (∀ h t', t = h :: t' → h ≠ k) →
      IsCyclical (mutateList M t) ∧
        (∀ p, t.getLast? = some p → IsIBiased (mutateList M t) p) := by
  intro M k hcyc hbias t
  induction t generalizing M k with
  | nil =>
    intro hred hhead
    refine ⟨?_, ?_⟩
    · simpa [mutateList] using hcyc
    · intro p hp
      simp at hp
  | cons h t' ih =>
    intro hred hhead
    have hhk : h ≠ k := hhead h t' rfl
    have hstep := lemma48 M k h hcyc hbias hhk
    rw [mutateList_cons]
    cases t' with
    | nil =>
      refine ⟨?_, ?_⟩
      · simpa [mutateList] using hstep.1
      · intro p hp
        have hp' : p = h := by simpa using hp.symm
        subst hp'
        simpa [mutateList] using hstep.2
    | cons x t'' =>
      have hred' : IsReduced (x :: t'') := (isReduced_cons_iff.mp hred).2
      have hxh : x ≠ h := (isReduced_cons_iff.mp hred).1 x t'' rfl
      have hhead' : ∀ a b, (x :: t'') = a :: b → a ≠ h := by
        intro a b hab
        have ha : a = x := ((List.cons.inj hab).1).symm
        rw [ha]; exact hxh
      have res := ih (mutate M h) h hstep.1 hstep.2 hred' hhead'
      refine ⟨res.1, ?_⟩
      intro p hp
      exact res.2 p (by simpa using hp)

theorem rank3Matrix_eq_cMA (α β γ : ℤ) :
    rank3Matrix α β γ = cMA (2*α) (2*β) γ (2*α*β) (β*γ) (α*γ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rank3Matrix, cMA] <;> ring

theorem rank3_cyclical_biased (α β γ : ℤ) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (h3 : 3 ≤ α*β*γ) :
    IsCyclical (rank3Matrix α β γ) ∧ ∀ i, IsIBiased (rank3Matrix α β γ) i := by
  have hB := rank3Matrix_eq_cMA α β γ
  have ha0 : 0 ≤ 2*α := by positivity
  have hb0 : 0 ≤ 2*β := by positivity
  have hc0 : 0 ≤ γ := le_of_lt hγ
  have hd0 : 0 ≤ 2*α*β := by positivity
  have he0 : 0 ≤ β*γ := by positivity
  have hf0 : 0 ≤ α*γ := by positivity
  have hr : rval (cMA (2*α) (2*β) γ (2*α*β) (β*γ) (α*γ)) = 4*α*β*γ := by
    rw [rval_cMA _ _ _ _ _ _ ha0 hb0 hc0]; ring
  have hv0 : cval (cMA (2*α) (2*β) γ (2*α*β) (β*γ) (α*γ)) 0 = 2*α*β*γ := by
    rw [cval_cMA_zero _ _ _ _ _ _ hb0 hf0]; ring
  have hv1 : cval (cMA (2*α) (2*β) γ (2*α*β) (β*γ) (α*γ)) 1 = 2*α*β*γ := by
    rw [cval_cMA_one _ _ _ _ _ _ hc0 hd0]
  have hv2 : cval (cMA (2*α) (2*β) γ (2*α*β) (β*γ) (α*γ)) 2 = 2*α*β*γ := by
    rw [cval_cMA_two _ _ _ _ _ _ ha0 he0]; ring
  have hsign : IsSignSkewSymmetric (cMA (2*α) (2*β) γ (2*α*β) (β*γ) (α*γ)) := by
    refine signSkew_of_patternA rfl rfl rfl ?_ ?_ ?_ ?_ ?_ ?_
    · simp [cMA]; positivity
    · simp [cMA]; positivity
    · simp [cMA]; exact hγ
    · simp [cMA]; positivity
    · simp [cMA]; positivity
    · simp [cMA]; positivity
  have hcyc : IsCyclical (cMA (2*α) (2*β) γ (2*α*β) (β*γ) (α*γ)) := by
    refine ⟨hsign, Or.inl ⟨?_, ?_, ?_⟩⟩
    · simp [cMA]; positivity
    · simp [cMA]; positivity
    · simp [cMA]; exact le_of_lt hγ
  have hb0 : IsIBiased (cMA (2*α) (2*β) γ (2*α*β) (β*γ) (α*γ)) 0 := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hr, hv0]; nlinarith
    · rw [hr, hv0]; nlinarith
    · intro j hj
      have hj' : j = 1 ∨ j = 2 := by fin_cases j <;> simp_all
      rcases hj' with rfl | rfl
      · rw [hr, hv1]; exact ⟨by nlinarith, by nlinarith⟩
      · rw [hr, hv2]; exact ⟨by nlinarith, by nlinarith⟩
  have hb1 : IsIBiased (cMA (2*α) (2*β) γ (2*α*β) (β*γ) (α*γ)) 1 := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hr, hv1]; nlinarith
    · rw [hr, hv1]; nlinarith
    · intro j hj
      have hj' : j = 0 ∨ j = 2 := by fin_cases j <;> simp_all
      rcases hj' with rfl | rfl
      · rw [hr, hv0]; exact ⟨by nlinarith, by nlinarith⟩
      · rw [hr, hv2]; exact ⟨by nlinarith, by nlinarith⟩
  have hb2 : IsIBiased (cMA (2*α) (2*β) γ (2*α*β) (β*γ) (α*γ)) 2 := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hr, hv2]; nlinarith
    · rw [hr, hv2]; nlinarith
    · intro j hj
      have hj' : j = 0 ∨ j = 1 := by fin_cases j <;> simp_all
      rcases hj' with rfl | rfl
      · rw [hr, hv0]; exact ⟨by nlinarith, by nlinarith⟩
      · rw [hr, hv1]; exact ⟨by nlinarith, by nlinarith⟩
  constructor
  · rw [hB]; exact hcyc
  · intro i
    rw [hB]
    fin_cases i
    · exact hb0
    · exact hb1
    · exact hb2

theorem prop_4_7 (α β γ : ℤ) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (h3 : 3 ≤ α*β*γ) :
    (∀ w : {l : List (Fin 3) // IsReduced l},
        IsSignSkewSymmetric (mutateList (rank3Matrix α β γ) w.val)) ∧
      ¬ IsSkewSymmetrizable (rank3Matrix α β γ) := by
  obtain ⟨hcyc, hbias⟩ := rank3_cyclical_biased α β γ hα hβ hγ h3
  have hne2 : α*β*γ ≠ 2 := by nlinarith
  refine ⟨?_, rank3_not_skewSymmetrizable α β γ hα hβ hγ hne2⟩
  rintro ⟨l, hlred⟩
  cases l with
  | nil => simpa [mutateList] using hcyc.isSignSkew
  | cons h t =>
    let k : Fin 3 := if h = 0 then 1 else 0
    have hk : h ≠ k := by
      fin_cases h <;> simp [k]
    have hcond : ∀ a : Fin 3, ∀ b : List (Fin 3), (h :: t) = a :: b → a ≠ k := by
      intro a b hab
      have ha : a = h := ((List.cons.inj hab).1).symm
      rw [ha]; exact hk
    have res := family_step (rank3Matrix α β γ) k hcyc (hbias k) (h :: t) hlred hcond
    exact res.1.isSignSkew

end Cluster

namespace Cluster

open Matrix

section MatrixEquiv

variable {n : ℕ} {P : Type*} [CommGroup P]

def MEquivalent (B : ℕ → Matrix (Fin n) (Fin n) ℤ) (u : ℕ → Fin n → P)
    (t t' : ℕ) : Prop :=
  ∃ σ : Equiv.Perm (Fin n),
    (∀ i j, B t' i j = B t (σ i) (σ j)) ∧ (∀ j, u t' j = u t (σ j))

theorem mEquivalent_refl (B : ℕ → Matrix (Fin n) (Fin n) ℤ) (u : ℕ → Fin n → P)
    (t : ℕ) : MEquivalent B u t t :=
  ⟨Equiv.refl _, by intro i j; rfl, by intro j; rfl⟩

theorem mEquivalent_symm {B : ℕ → Matrix (Fin n) (Fin n) ℤ} {u : ℕ → Fin n → P}
    {t t' : ℕ} (h : MEquivalent B u t t') : MEquivalent B u t' t := by
  obtain ⟨σ, hB, hu⟩ := h
  refine ⟨σ.symm, ?_, ?_⟩
  · intro i j
    have := hB (σ.symm i) (σ.symm j)
    simpa using this.symm
  · intro j
    have := hu (σ.symm j)
    simpa using this.symm

theorem mEquivalent_trans {B : ℕ → Matrix (Fin n) (Fin n) ℤ} {u : ℕ → Fin n → P}
    {t t' t'' : ℕ} (h1 : MEquivalent B u t t') (h2 : MEquivalent B u t' t'') :
    MEquivalent B u t t'' := by
  obtain ⟨σ1, hB1, hu1⟩ := h1
  obtain ⟨σ2, hB2, hu2⟩ := h2
  refine ⟨σ1 * σ2, ?_, ?_⟩
  · intro i j
    rw [hB2, hB1]
    rfl
  · intro j
    rw [hu2, hu1]
    rfl

end MatrixEquiv

section Graph

variable {V : Type*} {n : ℕ}

def mClass (s : Setoid V) (t : V) : Quotient s := Quotient.mk s t

def exchangeGraphAdj (s : Setoid V) (adj : V → Fin n → V) :
    Quotient s → Quotient s → Prop :=
  fun A B => ∃ t k, Quotient.mk s t = A ∧ Quotient.mk s (adj t k) = B

def neighborClass (s : Setoid V) (adj : V → Fin n → V) (t : V) (k : Fin n) :
    Quotient s :=
  Quotient.mk s (adj t k)

def NeighborCompatible (s : Setoid V) (adj : V → Fin n → V) : Prop :=
  ∀ ⦃t t' : V⦄, s t t' → ∃ σ : Equiv.Perm (Fin n),
    ∀ k, s (adj t' k) (adj t (σ k))

theorem classAdj_eq_image (s : Setoid V) (adj : V → Fin n → V)
    (hcompat : NeighborCompatible s adj) (t : V) :
    {B : Quotient s | exchangeGraphAdj s adj (Quotient.mk s t) B}
      = Set.range (neighborClass s adj t) := by
  ext B
  constructor
  · rintro ⟨t', k, ht', hB⟩
    
    obtain ⟨σ, hσ⟩ := hcompat (Setoid.symm (Quotient.exact ht'))
    refine ⟨σ k, ?_⟩
    show Quotient.mk s (adj t (σ k)) = B
    exact (Quotient.sound (hσ k)).symm.trans hB
  · rintro ⟨k, hk⟩
    subst hk
    exact ⟨t, k, rfl, rfl⟩

theorem exchangeGraph_n_regular (s : Setoid V) (adj : V → Fin n → V) (t : V)
    [DecidableEq (Quotient s)]
    (huniq : ∀ k₁ k₂ : Fin n,
      neighborClass s adj t k₁ = neighborClass s adj t k₂ → k₁ = k₂) :
    (Finset.univ.image (fun k : Fin n => neighborClass s adj t k)).card = n := by
  rw [Finset.card_image_of_injective]
  · simp
  · intro a b hab
    exact huniq a b hab

theorem classAdj_card (s : Setoid V) (adj : V → Fin n → V)
    (hcompat : NeighborCompatible s adj) (t : V) :
    {B : Quotient s | exchangeGraphAdj s adj (Quotient.mk s t) B}
      = Set.range (neighborClass s adj t) :=
  classAdj_eq_image s adj hcompat t

end Graph

end Cluster

namespace Cluster

open Matrix

variable {n : ℕ} {P : Type*} [SemiField P]

noncomputable def mutateU (B : Matrix (Fin n) (Fin n) ℤ) (u : Fin n → P)
    (k : Fin n) : Fin n → P :=
  fun i => if i = k then (u k)⁻¹
    else u i * (u k) ^ (max (B k i) 0) * (1 ⊕ₛ u k) ^ (-(B k i))

@[simp] theorem mutateU_apply_self (B : Matrix (Fin n) (Fin n) ℤ) (u : Fin n → P)
    (k : Fin n) : mutateU B u k k = (u k)⁻¹ := by
  simp [mutateU]

theorem mutateU_apply_of_ne (B : Matrix (Fin n) (Fin n) ℤ) (u : Fin n → P)
    {i k : Fin n} (h : i ≠ k) :
    mutateU B u k i = u i * (u k) ^ (max (B k i) 0) *
      (1 ⊕ₛ u k) ^ (-(B k i)) := by
  simp [mutateU, h]

structure NormData (n : ℕ) (P : Type*) where
  
  B : Matrix (Fin n) (Fin n) ℤ
  
  u : Fin n → P

noncomputable def mutateNorm (d : NormData n P) (k : Fin n) : NormData n P :=
  ⟨mutate d.B k, mutateU d.B d.u k⟩

noncomputable def mutateNormList (d : NormData n P) (l : List (Fin n)) : NormData n P :=
  l.foldl (fun d k => mutateNorm d k) d

theorem mutateU_key (u x y : P) (b : ℤ) :
    u * x ^ (max b 0) * y ^ (-b) * (x⁻¹) ^ (max (-b) 0) * (y * x⁻¹) ^ b = u := by
  simp only [_root_.mul_zpow, _root_.inv_zpow']
  have hx : x ^ (max b 0) * x ^ (-(max (-b) 0)) * x ^ (-b) = 1 := by
    rw [← _root_.zpow_add, ← _root_.zpow_add]
    have h : max b 0 + -(max (-b) 0) + -b = 0 := by omega
    rw [h, zpow_zero]
  have hy : y ^ (-b) * y ^ b = 1 := by
    rw [← _root_.zpow_add]
    have h : -b + b = 0 := by ring
    rw [h, zpow_zero]
  calc u * x ^ (max b 0) * y ^ (-b) * x ^ (-(max (-b) 0)) * (y ^ b * x ^ (-b))
      = u * (x ^ (max b 0) * x ^ (-(max (-b) 0)) * x ^ (-b)) *
          (y ^ (-b) * y ^ b) := by ac_rfl
    _ = u := by rw [hx, hy, mul_one, mul_one]

theorem mutateU_mutateU (B : Matrix (Fin n) (Fin n) ℤ) (u : Fin n → P) (k : Fin n) :
    mutateU (mutate B k) (mutateU B u k) k = u := by
  funext i
  by_cases hik : i = k
  · subst hik
    simp [mutateU]
  · rw [mutateU_apply_of_ne (B := mutate B k) (u := mutateU B u k) hik,
      mutateU_apply_of_ne (B := B) (u := u) hik, mutateU_apply_self,
      show mutate B k k i = - B k i from by simp [mutate]]
    
    simp only [neg_neg]
    rw [SemiField.one_addd_inv]
    exact mutateU_key (u i) (u k) (1 ⊕ₛ u k) (B k i)

theorem mutateNorm_involutive (d : NormData n P) (k : Fin n) :
    mutateNorm (mutateNorm d k) k = d := by
  cases d with
  | mk B u =>
    simp only [mutateNorm, NormData.mk.injEq]
    exact ⟨mutate_involutive B k, mutateU_mutateU B u k⟩

theorem foldl_reduceWord_eq {α : Type*} (step : α → Fin n → α)
    (hstep : ∀ a k, step (step a k) k = a) (a : α) (l : List (Fin n)) :
    (reduceWord l).foldl step a = l.foldl step a := by
  have key : ∀ m, ∀ (a : α), ∀ l : List (Fin n), l.length = m →
      (reduceWord l).foldl step a = l.foldl step a := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro a l hl
      match l with
      | [] => simp [reduceWord]
      | [x] => simp [reduceWord]
      | x :: y :: l' =>
        rw [reduceWord]
        by_cases hxy : x = y
        · rw [if_pos hxy]
          have hl' : l'.length + 2 = m := by simpa using hl
          have hlt : l'.length < m := by omega
          rw [ih l'.length hlt a l' rfl]
          rw [← hxy]
          simp only [List.foldl_cons]
          rw [hstep]
        · rw [if_neg hxy]
          have hl' : (y :: l').length + 1 = m := by simpa using hl
          have hlt : (y :: l').length < m := by omega
          simp only [List.foldl_cons]
          rw [ih (y :: l').length hlt (step a x) (y :: l') rfl]
          simp only [List.foldl_cons]
  exact key l.length a l rfl

theorem mutateNormList_reduceWord (d : NormData n P) (l : List (Fin n)) :
    mutateNormList d (reduceWord l) = mutateNormList d l :=
  foldl_reduceWord_eq (fun d k => mutateNorm d k) (by
    intro d k
    exact mutateNorm_involutive d k) d l

theorem normalized_determined_by_initial (d : NormData n P) {l₁ l₂ : List (Fin n)}
    (h : reduceWord l₁ = reduceWord l₂) :
    mutateNormList d l₁ = mutateNormList d l₂ := by
  rw [← mutateNormList_reduceWord d l₁, ← mutateNormList_reduceWord d l₂, h]

end Cluster

namespace Cluster

open Matrix

variable {n : ℕ}

def rectMatrix {ρ : Type*} (B : Matrix (Fin n) (Fin n) ℤ) (C : Matrix ρ (Fin n) ℤ) :
    Matrix (Fin n ⊕ ρ) (Fin n) ℤ
  | Sum.inl i, j => B i j
  | Sum.inr a, j => C a j

def rectMutate {ρ : Type*} [DecidableEq ρ] (M : Matrix (Fin n ⊕ ρ) (Fin n) ℤ)
    (k : Fin n) : Matrix (Fin n ⊕ ρ) (Fin n) ℤ :=
  fun i j => if i = Sum.inl k ∨ j = k then - M i j
    else M i j + mutCoeff (M i k) (M (Sum.inl k) j)

theorem rectMatrix_mutate {ρ : Type*} [DecidableEq ρ] (B : Matrix (Fin n) (Fin n) ℤ)
    (C : Matrix ρ (Fin n) ℤ) (k : Fin n) :
    rectMatrix (mutate B k) (mutateGeomCoeff B C k) = rectMutate (rectMatrix B C) k := by
  ext i j
  rcases i with i | a
  · by_cases hik : i = k
    · rw [hik]; simp [rectMatrix, rectMutate, mutate]
    · by_cases hjk : j = k
      · rw [hjk]; simp [rectMatrix, rectMutate, hik, mutate]
      · simp [rectMatrix, rectMutate, hik, hjk, mutate]
  · by_cases hjk : j = k
    · rw [hjk]; simp [rectMatrix, rectMutate, mutateGeomCoeff]
    · simp [rectMatrix, rectMutate, hjk, mutateGeomCoeff]

theorem rectMutate_involutive {ρ : Type*} [DecidableEq ρ]
    (M : Matrix (Fin n ⊕ ρ) (Fin n) ℤ) (k : Fin n) :
    rectMutate (rectMutate M k) k = M := by
  ext i j
  by_cases hik : i = Sum.inl k
  · rw [hik]; simp [rectMutate]
  by_cases hjk : j = k
  · rw [hjk]; simp [rectMutate, hik]
  simp [rectMutate, hik, hjk]
  rw [mutCoeff_neg_neg]
  ring

theorem rectMatrix_injective_right {ρ : Type*} (B : Matrix (Fin n) (Fin n) ℤ)
    {C₁ C₂ : Matrix ρ (Fin n) ℤ} (h : rectMatrix B C₁ = rectMatrix B C₂) : C₁ = C₂ := by
  ext a j
  have := congrFun (congrFun h (Sum.inr a)) j
  simpa [rectMatrix] using this

theorem mutateGeomCoeff_involutive {ρ : Type*} [DecidableEq ρ] (B : Matrix (Fin n) (Fin n) ℤ)
    (C : Matrix ρ (Fin n) ℤ) (k : Fin n) :
    mutateGeomCoeff (mutate B k) (mutateGeomCoeff B C k) k = C := by
  have h : rectMatrix B (mutateGeomCoeff (mutate B k) (mutateGeomCoeff B C k) k) =
      rectMatrix B C := by
    have h1 := rectMatrix_mutate (mutate B k) (mutateGeomCoeff B C k) k
    rw [mutate_involutive] at h1
    rw [rectMatrix_mutate B C k, rectMutate_involutive] at h1
    exact h1
  exact rectMatrix_injective_right B h

structure GeomData (n : ℕ) (ρ : Type*) where
  
  B : Matrix (Fin n) (Fin n) ℤ
  
  C : Matrix ρ (Fin n) ℤ

def mutateGeom (d : GeomData n ρ) (k : Fin n) : GeomData n ρ :=
  ⟨mutate d.B k, mutateGeomCoeff d.B d.C k⟩

def mutateGeomList (d : GeomData n ρ) (l : List (Fin n)) : GeomData n ρ :=
  l.foldl (fun d k => mutateGeom d k) d

theorem mutateGeomList_reduceWord [DecidableEq ρ] (d : GeomData n ρ) (l : List (Fin n)) :
    mutateGeomList d (reduceWord l) = mutateGeomList d l :=
  foldl_reduceWord_eq (fun d k => mutateGeom d k) (by
    intro d k
    cases d with
    | mk B C =>
      simp only [mutateGeom, GeomData.mk.injEq]
      exact ⟨mutate_involutive B k, mutateGeomCoeff_involutive B C k⟩) d l

theorem geom_determined_by_initial [DecidableEq ρ] (d : GeomData n ρ) {l₁ l₂ : List (Fin n)}
    (h : reduceWord l₁ = reduceWord l₂) :
    mutateGeomList d l₁ = mutateGeomList d l₂ := by
  rw [← mutateGeomList_reduceWord d l₁, ← mutateGeomList_reduceWord d l₂, h]

theorem mutateList_isSkewSymmetrizable {ι : Type*} [DecidableEq ι]
    (l : List ι) :
    ∀ (B : Matrix ι ι ℤ), IsSkewSymmetrizable B →
      IsSkewSymmetrizable (mutateList B l) := by
  induction l with
  | nil => intro B h; simpa [mutateList] using h
  | cons k l ih =>
    intro B h
    rw [mutateList_cons]
    exact ih (mutate B k) (isSkewSymmetrizable_mutate h k)

theorem mutateList_isSignSkewSymmetric {ι : Type*} [DecidableEq ι]
    (l : List ι) (B : Matrix ι ι ℤ) (h : IsSkewSymmetrizable B) :
    IsSignSkewSymmetric (mutateList B l) :=
  isSignSkewSymmetric_of_skewSymmetrizable (mutateList_isSkewSymmetrizable l B h)

theorem prop_4_5_family {ι : Type*} [DecidableEq ι] (B : Matrix ι ι ℤ)
    (h : IsSkewSymmetrizable B) {l₁ l₂ : List ι} (hred : reduceWord l₁ = reduceWord l₂) :
    mutateList B l₁ = mutateList B l₂ ∧ IsSkewSymmetrizable (mutateList B l₁) ∧
      IsSignSkewSymmetric (mutateList B l₁) :=
  ⟨mutateList_wellDefined B hred,
   mutateList_isSkewSymmetrizable l₁ B h,
   mutateList_isSignSkewSymmetric l₁ B h⟩

end Cluster

namespace Cluster

open Matrix

variable {V : Type*} {n : ℕ} {P : Type*} [CommGroup P]

structure ExchangePatternData (V : Type*) (n : ℕ) (P : Type*) [CommGroup P] where
  
  adj : V → V → Prop
  
  label : V → V → Fin n
  
  B : V → Matrix (Fin n) (Fin n) ℤ
  
  coeff : V → Fin n → P
  
  signSkew : ∀ t, IsSignSkewSymmetric (B t)
  
  mutate_adj : ∀ ⦃t t'⦄, adj t t' → B t' = mutate (B t) (label t t')
  
  coeff_rel : ∀ (t₁ t₂ t₃ t₄ : V) (i j : Fin n), i ≠ j →
    adj t₁ t₂ → label t₁ t₂ = i → adj t₂ t₃ → label t₂ t₃ = j →
    adj t₃ t₄ → label t₃ t₄ = i →
    coeffRelationAt (B t₁) (coeff t₁ i) (coeff t₂ i) (coeff t₃ i) (coeff t₄ i)
      (coeff t₂ j) (coeff t₃ j) i j

def patternMonomial (D : ExchangePatternData V n P) (t : V) (j : Fin n) :
    Monomial P n :=
  exchangeMonomial (D.B t) (D.coeff t j) j

theorem pattern_axioms (D : ExchangePatternData V n P) :
    
    (∀ (t : V) (j : Fin n), (patternMonomial D t j).NotContains j) ∧
    
    (∀ ⦃t t' : V⦄ ⦃i j : Fin n⦄, D.adj t t' → D.label t t' = j →
      (patternMonomial D t j).Contains i → (patternMonomial D t' j).NotContains i) ∧
    
    (∀ ⦃t₁ t₂ t₃ : V⦄ ⦃i j : Fin n⦄, i ≠ j →
      D.adj t₁ t₂ → D.label t₁ t₂ = i → D.adj t₂ t₃ → D.label t₂ t₃ = j →
      ((patternMonomial D t₁ i).Contains j ↔ (patternMonomial D t₂ j).Contains i)) ∧
    
    (∀ (t₁ t₂ t₃ t₄ : V) (i j : Fin n), i ≠ j →
      D.adj t₁ t₂ → D.label t₁ t₂ = i → D.adj t₂ t₃ → D.label t₂ t₃ = j →
      D.adj t₃ t₄ → D.label t₃ t₄ = i →
      axiom27At (D.B t₁) (D.coeff t₁ i) (D.coeff t₂ i) (D.coeff t₃ i)
        (D.coeff t₄ i) (D.coeff t₂ j) (D.coeff t₃ j) i j) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · 
    intro t j
    exact exchangeMonomial_notContains_self (D.signSkew t) (D.coeff t j) j
  · 
    intro t t' i j hAdj hLabel hContain
    have hB : D.B t' = mutate (D.B t) j := by
      rw [D.mutate_adj hAdj, hLabel]
    rw [patternMonomial, hB]
    exact exchangeMonomial_notContains_mutate (D.signSkew t) (D.coeff t j) (D.coeff t' j)
      hContain
  · 
    intro t₁ t₂ t₃ i j hij hAdj₁ hLabel₁ hAdj₂ hLabel₂
    have hB₂ : D.B t₂ = mutate (D.B t₁) i := by
      rw [D.mutate_adj hAdj₁, hLabel₁]
    rw [patternMonomial, patternMonomial, hB₂]
    exact exchangeMonomial_contains_swap (D.signSkew t₁) (D.coeff t₁ i) (D.coeff t₂ j) hij
  · 
    intro t₁ t₂ t₃ t₄ i j hij hAdj₁ hLabel₁ hAdj₂ hLabel₂ hAdj₃ hLabel₃
    exact axiom27_of_coeffRelation (D.B t₁) (D.signSkew t₁) i j hij
      (D.coeff t₁ i) (D.coeff t₂ i) (D.coeff t₃ i) (D.coeff t₄ i)
      (D.coeff t₂ j) (D.coeff t₃ j)
      (D.coeff_rel t₁ t₂ t₃ t₄ i j hij hAdj₁ hLabel₁ hAdj₂ hLabel₂ hAdj₃ hLabel₃)

end Cluster

namespace Cluster

variable {P : Type*} [CommGroup P]

noncomputable def a1a1Seq (u₁ u₂ : P) : ℕ → P
  | 0 => u₁
  | 1 => u₂
  | (n + 2) => (a1a1Seq u₁ u₂ n)⁻¹

theorem a1a1Seq_rec (u₁ u₂ : P) (n : ℕ) :
    a1a1Seq u₁ u₂ (n + 2) * a1a1Seq u₁ u₂ n = (1 : P) := by
  cases n with
  | zero => simp [a1a1Seq]
  | succ k =>
    simp only [a1a1Seq]
    exact inv_mul_cancel _

theorem prop_6_2_A1A1 (u₁ u₂ : P) (n : ℕ) :
    a1a1Seq u₁ u₂ (n + 4) = a1a1Seq u₁ u₂ n := by
  change (a1a1Seq u₁ u₂ (n + 2))⁻¹ = a1a1Seq u₁ u₂ n
  rw [show a1a1Seq u₁ u₂ (n + 2) = (a1a1Seq u₁ u₂ n)⁻¹ from rfl, inv_inv]

variable {P : Type*} [SemiField P]

theorem seq_period_five (f : ℕ → P)
    (hrec : ∀ n, f (n + 2) * f n = 1 ⊕ₛ f (n + 1))
    (h5 : f 5 = f 0) (h6 : f 6 = f 1) :
    ∀ n, f (n + 5) = f n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simpa using h5
    | 1 => simpa [Nat.add_comm] using h6
    | (k + 2) =>
      have h1 : f (k + 5) = f k := ih k (by omega)
      have h2 : f (k + 6) = f (k + 1) := ih (k + 1) (by omega)
      have h7 := hrec (k + 5)
      rw [show k + 5 + 2 = k + 7 by omega, show k + 5 + 1 = k + 6 by omega,
        h1, h2] at h7
      have h2rec := hrec k
      rw [← h2rec] at h7
      exact mul_right_cancel h7

variable {P : Type*} [SemiField P]

noncomputable def a2Seq (u₁ u₂ : P) : ℕ → P
  | 0 => u₁
  | 1 => u₂
  | (n + 2) => (1 ⊕ₛ a2Seq u₁ u₂ (n + 1)) * (a2Seq u₁ u₂ n)⁻¹

theorem a2Seq_rec (u₁ u₂ : P) (n : ℕ) :
    a2Seq u₁ u₂ (n + 2) * a2Seq u₁ u₂ n = 1 ⊕ₛ a2Seq u₁ u₂ (n + 1) := by
  cases n with
  | zero => simp [a2Seq, mul_assoc]
  | succ k =>
    simp only [a2Seq]
    rw [mul_assoc, inv_mul_cancel, mul_one]

theorem one_add_mul_one_add (x y : P) :
    (1 ⊕ₛ x) * (1 ⊕ₛ y) = 1 ⊕ₛ x ⊕ₛ y ⊕ₛ x * y := by
  rw [SemiField.mul_addd, SemiField.add_mul, mul_one]
  rw [SemiField.add_mul, mul_one, one_mul]
  rw [← SemiField.add_assoc]

theorem a2Seq_three (u₁ u₂ : P) :
    a2Seq u₁ u₂ 3 = (1 ⊕ₛ u₁ ⊕ₛ u₂) * (u₁ * u₂)⁻¹ := by
  have h1 : (1 ⊕ₛ (1 ⊕ₛ u₂) * u₁⁻¹) = (u₁ ⊕ₛ (1 ⊕ₛ u₂)) * u₁⁻¹ := by
    conv_rhs => rw [SemiField.add_mul, mul_inv_cancel]
  have h2 : (u₁ * u₂)⁻¹ = u₁⁻¹ * u₂⁻¹ := by
    rw [mul_inv, mul_comm]
  simp only [a2Seq]
  rw [h1, h2]
  rw [show u₁ ⊕ₛ (1 ⊕ₛ u₂) = 1 ⊕ₛ u₁ ⊕ₛ u₂ by
    rw [SemiField.add_comm u₁ (1 ⊕ₛ u₂), SemiField.add_assoc,
      SemiField.add_comm u₂ u₁, ← SemiField.add_assoc]]
  rw [mul_assoc]

theorem mul_inv_cancel_comm2 (a b c : P) : a * b * c * b⁻¹ = a * c := by
  rw [mul_assoc a b c, mul_comm b c, ← mul_assoc a c b, mul_inv_cancel_right]

theorem inv_mul_mid (b c : P) : b⁻¹ * c * b = c := by
  rw [mul_comm b⁻¹ c, inv_mul_cancel_right]

theorem group_inv_cancel_four (A B x y : P) :
    A * B * (x * y)⁻¹ * (B * x⁻¹)⁻¹ = A * y⁻¹ := by
  simp only [mul_inv, inv_inv]
  rw [show A * B * (x⁻¹ * y⁻¹) * (B⁻¹ * x) =
      A * B * (x⁻¹ * y⁻¹ * x) * B⁻¹ by ac_rfl]
  rw [mul_inv_cancel_comm2 A B (x⁻¹ * y⁻¹ * x)]
  rw [inv_mul_mid x y⁻¹]

theorem a2Seq_four (u₁ u₂ : P) :
    a2Seq u₁ u₂ 4 = (1 ⊕ₛ u₁) * u₂⁻¹ := by
  have h3 : 1 ⊕ₛ a2Seq u₁ u₂ 3 = (1 ⊕ₛ u₁ ⊕ₛ u₂ ⊕ₛ u₁ * u₂) * (u₁ * u₂)⁻¹ := by
    rw [a2Seq_three]
    conv_rhs => rw [SemiField.add_mul, mul_inv_cancel]
    rw [SemiField.add_comm]
  rw [show a2Seq u₁ u₂ 4 = (1 ⊕ₛ a2Seq u₁ u₂ 3) * (a2Seq u₁ u₂ 2)⁻¹ from rfl]
  rw [show a2Seq u₁ u₂ 2 = (1 ⊕ₛ u₂) * u₁⁻¹ from rfl]
  rw [h3, ← one_add_mul_one_add]
  exact group_inv_cancel_four (1 ⊕ₛ u₁) (1 ⊕ₛ u₂) u₁ u₂

theorem mul_inv_cancel_comm_swap (a b : P) : a * b * a⁻¹ = b := by
  rw [mul_comm a b, mul_inv_cancel_right]

theorem group_cancel_five (S x y : P) :
    (S * y⁻¹) * (S * (x * y)⁻¹)⁻¹ = x := by
  rw [_root_.mul_inv_rev, inv_inv]
  rw [show (S * y⁻¹) * ((x * y) * S⁻¹) = S * (y⁻¹ * (x * y)) * S⁻¹ by ac_rfl]
  rw [mul_inv_cancel_comm_swap]
  rw [← mul_assoc, inv_mul_mid]

theorem group_cancel_six (A y : P) : A * (A * y⁻¹)⁻¹ = y := by
  simp only [mul_inv, inv_inv]
  rw [← mul_assoc, mul_inv_cancel, one_mul]

theorem a2Seq_five (u₁ u₂ : P) : a2Seq u₁ u₂ 5 = u₁ := by
  have h4 : 1 ⊕ₛ a2Seq u₁ u₂ 4 = (1 ⊕ₛ u₁ ⊕ₛ u₂) * u₂⁻¹ := by
    rw [a2Seq_four]
    conv_rhs => rw [SemiField.add_mul, mul_inv_cancel]
    rw [SemiField.add_comm]
  rw [show a2Seq u₁ u₂ 5 = (1 ⊕ₛ a2Seq u₁ u₂ 4) * (a2Seq u₁ u₂ 3)⁻¹ from rfl]
  rw [h4, a2Seq_three]
  exact group_cancel_five (1 ⊕ₛ u₁ ⊕ₛ u₂) u₁ u₂

theorem a2Seq_six (u₁ u₂ : P) : a2Seq u₁ u₂ 6 = u₂ := by
  rw [show a2Seq u₁ u₂ 6 = (1 ⊕ₛ a2Seq u₁ u₂ 5) * (a2Seq u₁ u₂ 4)⁻¹ from rfl]
  rw [a2Seq_five, a2Seq_four]
  exact group_cancel_six (1 ⊕ₛ u₁) u₂

theorem prop_6_2_A2 (u₁ u₂ : P) (n : ℕ) :
    a2Seq u₁ u₂ (n + 5) = a2Seq u₁ u₂ n :=
  seq_period_five (a2Seq u₁ u₂) (a2Seq_rec u₁ u₂) (a2Seq_five u₁ u₂)
    (a2Seq_six u₁ u₂) n

end Cluster

namespace Cluster

def plusPart (v : Fin 2 → ℤ) : Fin 2 → ℤ := fun i => max (v i) 0

@[simp] theorem plusPart_apply (v : Fin 2 → ℤ) (i : Fin 2) :
    plusPart v i = max (v i) 0 := rfl

def alpha1 : Fin 2 → ℤ := ![1, 0]

def alpha2 : Fin 2 → ℤ := ![0, 1]

def deltaMod (r : ZMod 5) : Fin 2 → ℤ :=
  if r = 1 then ![-1, 0]
  else if r = 2 then ![0, -1]
  else if r = 3 then ![1, 0]
  else if r = 4 then ![1, 1]
  else ![0, 1]

def deltaA2 (m : ℤ) : Fin 2 → ℤ := deltaMod (m : ZMod 5)

theorem deltaA2_period (m : ℤ) : deltaA2 (m + 5) = deltaA2 m := by
  unfold deltaA2
  have h : ((m + 5 : ℤ) : ZMod 5) = (m : ZMod 5) := by
    push_cast
    rw [show (5 : ZMod 5) = 0 from by decide, add_zero]
  rw [h]

theorem deltaA2_recurrence (m : ℤ) :
    deltaA2 (m + 1) + deltaA2 (m - 1) = plusPart (deltaA2 m) := by
  have h1 : ((m + 1 : ℤ) : ZMod 5) = (m : ZMod 5) + 1 := by push_cast; ring
  have h2 : ((m - 1 : ℤ) : ZMod 5) = (m : ZMod 5) - 1 := by push_cast; ring
  simp only [deltaA2, h1, h2]
  generalize (m : ZMod 5) = r
  fin_cases r <;> decide

theorem deltaA2_one : deltaA2 1 = ![-1, 0] := by decide
theorem deltaA2_two : deltaA2 2 = ![0, -1] := by decide
theorem deltaA2_three : deltaA2 3 = ![1, 0] := by decide
theorem deltaA2_four : deltaA2 4 = ![1, 1] := by decide
theorem deltaA2_five : deltaA2 5 = ![0, 1] := by decide
theorem deltaA2_zero : deltaA2 0 = ![0, 1] := by decide

theorem deltaA2_roots :
    deltaA2 1 = -alpha1 ∧ deltaA2 2 = -alpha2 ∧
    deltaA2 3 = alpha1 ∧ deltaA2 4 = alpha1 + alpha2 ∧ deltaA2 5 = alpha2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

def weylS1 (v : Fin 2 → ℤ) : Fin 2 → ℤ := fun i =>
  if i = 0 then - v 0 + v 1 else v 1

def weylS2 (v : Fin 2 → ℤ) : Fin 2 → ℤ := fun i =>
  if i = 0 then v 0 else v 0 - v 1

theorem weylS1_involutive (v : Fin 2 → ℤ) : weylS1 (weylS1 v) = v := by
  funext i; fin_cases i <;> simp [weylS1]

theorem weylS2_involutive (v : Fin 2 → ℤ) : weylS2 (weylS2 v) = v := by
  funext i; fin_cases i <;> simp [weylS2]

theorem deltaA2_four_eq_s1_alpha2 : deltaA2 4 = weylS1 alpha2 := by
  funext i; fin_cases i <;> decide

theorem deltaA2_neg_one_eq_s2_alpha1 : deltaA2 (-1) = weylS2 alpha1 := by
  funext i; fin_cases i <;> decide

theorem deltaA2_three_eq_neg_one : deltaA2 3 = - deltaA2 1 := by
  funext i; fin_cases i <;> decide

def coxeterNumber (b c : ℕ) : Option ℕ :=
  if b * c = 0 then some 2
  else if b * c = 1 then some 3
  else if b * c = 2 then some 4
  else if b * c = 3 then some 6
  else none

theorem coxeterNumber_A2 : coxeterNumber 1 1 = some 3 := by decide

def IsFiniteRank2 (b c : ℕ) : Prop := b * c ≤ 3

theorem isFiniteRank2_iff_coxeterNumber (b c : ℕ) :
    IsFiniteRank2 b c ↔ (coxeterNumber b c).isSome := by
  unfold IsFiniteRank2 coxeterNumber
  by_cases h0 : b * c = 0
  · rw [if_pos h0]; simp; omega
  by_cases h1 : b * c = 1
  · rw [if_neg h0, if_pos h1]; simp; omega
  by_cases h2 : b * c = 2
  · rw [if_neg h0, if_neg h1, if_pos h2]; simp; omega
  by_cases h3 : b * c = 3
  · rw [if_neg h0, if_neg h1, if_neg h2, if_pos h3]; simp; omega
  · rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3]; simp; omega

end Cluster

namespace Cluster

open Matrix

def gS1 (b : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![ -1, b; 0, 1]

def gS2 (c : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![ 1, 0; c, -1]

def gAct (M : Matrix (Fin 2) (Fin 2) ℤ) (v : Fin 2 → ℤ) : Fin 2 → ℤ := M.mulVec v

def gw1 (b c : ℤ) : ℕ → Matrix (Fin 2) (Fin 2) ℤ
  | 0 => 1
  | (m + 1) => gw1 b c m * (if m % 2 = 0 then gS1 b else gS2 c)

def gw2 (b c : ℤ) : ℕ → Matrix (Fin 2) (Fin 2) ℤ
  | 0 => 1
  | (m + 1) => gw2 b c m * (if m % 2 = 0 then gS2 c else gS1 b)

def gAlpha1 : Fin 2 → ℤ := ![1, 0]

def gAlpha2 : Fin 2 → ℤ := ![0, 1]

def gPlusPart (v : Fin 2 → ℤ) : Fin 2 → ℤ := fun i => max (v i) 0

def gRoot (m : ℕ) : Fin 2 → ℤ := if m % 2 = 0 then gAlpha1 else gAlpha2

@[simp] theorem gS1_zero_one (b : ℤ) : gS1 b 0 1 = b := by simp [gS1]
@[simp] theorem gS1_zero_zero (b : ℤ) : gS1 b 0 0 = -1 := by simp [gS1]
@[simp] theorem gS1_one_zero (b : ℤ) : gS1 b 1 0 = 0 := by simp [gS1]
@[simp] theorem gS1_one_one (b : ℤ) : gS1 b 1 1 = 1 := by simp [gS1]
@[simp] theorem gS2_zero_zero (c : ℤ) : gS2 c 0 0 = 1 := by simp [gS2]
@[simp] theorem gS2_zero_one (c : ℤ) : gS2 c 0 1 = 0 := by simp [gS2]
@[simp] theorem gS2_one_zero (c : ℤ) : gS2 c 1 0 = c := by simp [gS2]
@[simp] theorem gS2_one_one (c : ℤ) : gS2 c 1 1 = -1 := by simp [gS2]

theorem gAct_gS1 (b : ℤ) (v : Fin 2 → ℤ) :
    gAct (gS1 b) v = ![ - v 0 + b * v 1, v 1] := by
  funext i; fin_cases i <;> simp [gAct, gS1, Matrix.mulVec, Matrix.vecHead, Matrix.vecTail]

theorem gAct_gS2 (c : ℤ) (v : Fin 2 → ℤ) :
    gAct (gS2 c) v = ![ v 0, c * v 0 - v 1] := by
  funext i; fin_cases i <;>
    simp [gAct, gS2, Matrix.mulVec, Matrix.vecHead, Matrix.vecTail] <;> ring

theorem gAct_mul (M N : Matrix (Fin 2) (Fin 2) ℤ) (v : Fin 2 → ℤ) :
    gAct (M * N) v = gAct M (gAct N v) := by
  rw [gAct, gAct, gAct, ← Matrix.mulVec_mulVec]

@[simp] theorem gAct_one (v : Fin 2 → ℤ) :
    gAct (1 : Matrix (Fin 2) (Fin 2) ℤ) v = v := by
  rw [gAct, Matrix.one_mulVec]

theorem gAct_gS1_alpha1 (b : ℤ) : gAct (gS1 b) gAlpha1 = - gAlpha1 := by
  rw [gAct_gS1]; funext i; fin_cases i <;> simp [gAlpha1, Matrix.vecHead, Matrix.vecTail]

theorem gAct_gS1_alpha2 (b : ℤ) :
    gAct (gS1 b) gAlpha2 = fun i => b * gAlpha1 i + gAlpha2 i := by
  rw [gAct_gS1]; funext i; fin_cases i <;> simp [gAlpha1, gAlpha2, Matrix.vecHead, Matrix.vecTail]

theorem gAct_gS2_alpha2 (c : ℤ) : gAct (gS2 c) gAlpha2 = - gAlpha2 := by
  rw [gAct_gS2]; funext i; fin_cases i <;> simp [gAlpha2, Matrix.vecHead, Matrix.vecTail]

theorem gAct_gS2_alpha1 (c : ℤ) :
    gAct (gS2 c) gAlpha1 = fun i => gAlpha1 i + c * gAlpha2 i := by
  rw [gAct_gS2]; funext i; fin_cases i <;> simp [gAlpha1, gAlpha2, Matrix.vecHead, Matrix.vecTail]

def gDelta : (b c : ℤ) → ℕ → Fin 2 → ℤ
  | b, c, 0 => ![0, 1]
  | _, _, 1 => ![-1, 0]
  | _, _, 2 => ![0, -1]
  | b, c, (n + 3) =>
      let m := n + 2
      let coeff := if m % 2 = 1 then b else c
      (fun i => coeff * gPlusPart (gDelta b c (n + 2)) i) - gDelta b c (n + 1)
termination_by _ _ n => n

theorem gDelta_rec (b c : ℤ) (n : ℕ) :
    gDelta b c (n + 3) + gDelta b c (n + 1) =
      (fun i => (if (n + 2) % 2 = 1 then b else c) * gPlusPart (gDelta b c (n + 2)) i) := by
  rw [gDelta.eq_4]
  funext i
  simp

theorem gDelta_rec_one (b c : ℤ) :
    gDelta b c 2 + gDelta b c 0 = fun i => b * gPlusPart (gDelta b c 1) i := by
  rw [gDelta.eq_3, gDelta.eq_1, gDelta.eq_2]
  funext i; fin_cases i <;>
    simp [gPlusPart, Matrix.vecHead, Matrix.vecTail]

theorem gDelta_rec_two (b c : ℤ) :
    gDelta b c 3 + gDelta b c 1 = fun i => c * gPlusPart (gDelta b c 2) i := by
  rw [gDelta.eq_4, gDelta.eq_2, gDelta.eq_3]
  funext i; fin_cases i <;>
    simp [gPlusPart, Matrix.vecHead, Matrix.vecTail]

theorem gDelta_three (b c : ℤ) : gDelta b c 3 = gAlpha1 := by
  have h := gDelta_rec_two b c
  have h1 : gDelta b c 2 = ![0, -1] := gDelta.eq_3 b c
  have h2 : gDelta b c 1 = ![-1, 0] := gDelta.eq_2 b c
  rw [h1, h2] at h
  have h0 := congrFun h 0
  have h1' := congrFun h 1
  simp [gPlusPart, Matrix.vecHead, Matrix.vecTail] at h0 h1'
  funext i; fin_cases i <;> simp [gAlpha1, Matrix.vecHead, Matrix.vecTail] <;> linarith

theorem gDelta_four (b c : ℤ) (hb : 0 ≤ b) :
    gDelta b c 4 = fun i => b * gAlpha1 i + gAlpha2 i := by
  have h := gDelta_rec (b := b) (c := c) 1
  have h3 : gDelta b c 3 = gAlpha1 := gDelta_three b c
  have h2 : gDelta b c 2 = ![0, -1] := gDelta.eq_3 b c
  rw [h2, h3] at h
  have h0 := congrFun h 0
  have h1' := congrFun h 1
  simp [gPlusPart, gAlpha1, Matrix.vecHead, Matrix.vecTail, max_eq_left hb] at h0 h1'
  funext i; fin_cases i <;>
    simp [gAlpha1, gAlpha2, Matrix.vecHead, Matrix.vecTail] <;> linarith

theorem gDelta_five (b c : ℤ) (hb : 0 ≤ b) :
    gDelta b c 5 = fun i => (b * c - 1) * gAlpha1 i + c * gAlpha2 i := by
  have h := gDelta_rec (b := b) (c := c) 2
  have h3 : gDelta b c 3 = gAlpha1 := gDelta_three b c
  have h4 := gDelta_four b c hb
  rw [h3, h4] at h
  have h0 := congrFun h 0
  have h1' := congrFun h 1
  simp [gPlusPart, gAlpha1, gAlpha2, Matrix.vecHead, Matrix.vecTail, max_eq_left hb] at h0 h1'
  funext i; fin_cases i <;>
    simp [gAlpha1, gAlpha2, Matrix.vecHead, Matrix.vecTail] <;> linarith

theorem gDelta_formula_zero (b c : ℤ) :
    gDelta b c 3 = gAct (gw1 b c 0) (gRoot 0) := by
  rw [gDelta_three, show gRoot 0 = gAlpha1 from by simp [gRoot]]
  simp [gAct, gw1, gAlpha1, Matrix.vecHead, Matrix.vecTail]

theorem gDelta_formula_one (b c : ℤ) (hb : 0 ≤ b) :
    gDelta b c 4 = gAct (gw1 b c 1) (gRoot 1) := by
  rw [gDelta_four b c hb, show gRoot 1 = gAlpha2 from by simp [gRoot],
    show gw1 b c 1 = gS1 b from by simp [gw1], gAct_gS1_alpha2]

theorem gDelta_formula_two (b c : ℤ) (hb : 0 ≤ b) :
    gDelta b c 5 = gAct (gw1 b c 2) (gRoot 2) := by
  rw [gDelta_five b c hb, show gRoot 2 = gAlpha1 from by simp [gRoot],
    show gw1 b c 2 = gS1 b * gS2 c from by simp [gw1],
    gAct_mul, gAct_gS2_alpha1, gAct_gS1]
  funext i; fin_cases i <;>
    simp [gAlpha1, gAlpha2, Matrix.vecHead, Matrix.vecTail] <;> ring

theorem gDelta_period_even (b c : ℤ) (p : ℕ) (hp : p % 2 = 0)
    (h0 : gDelta b c p = gDelta b c 0)
    (h1 : gDelta b c (p + 1) = gDelta b c 1)
    (h2 : gDelta b c (p + 2) = gDelta b c 2) :
    ∀ m, gDelta b c (m + p) = gDelta b c m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 => simpa using h0
    | 1 =>
      have h : gDelta b c (1 + p) = gDelta b c 1 := by rw [Nat.add_comm]; exact h1
      simpa using h
    | 2 =>
      have h : gDelta b c (2 + p) = gDelta b c 2 := by rw [Nat.add_comm]; exact h2
      simpa using h
    | (n + 3) =>
      have harg : (n + 3) + p = (n + p) + 3 := by omega
      rw [harg, gDelta.eq_4, gDelta.eq_4]
      have ih1 : gDelta b c (n + p + 1) = gDelta b c (n + 1) := by
        have := ih (n+1) (by omega)
        rwa [show n + 1 + p = n + p + 1 by omega] at this
      have ih2 : gDelta b c (n + p + 2) = gDelta b c (n + 2) := by
        have := ih (n+2) (by omega)
        rwa [show n + 2 + p = n + p + 2 by omega] at this
      have hcoeff : (if (n + p + 2) % 2 = 1 then b else c) =
          (if (n + 2) % 2 = 1 then b else c) := by
        have hm : (n + p + 2) % 2 = (n + 2) % 2 := by omega
        rw [hm]
      rw [ih1, ih2, hcoeff]

macro "gdelta_eval" : tactic =>
  `(tactic| simp [gDelta.eq_1, gDelta.eq_2, gDelta.eq_3, gDelta.eq_4, gPlusPart, gw1,
      gAct_mul, gAct_gS1, gAct_gS2, gRoot, gAlpha1, gAlpha2,
      Matrix.vecHead, Matrix.vecTail])

theorem gDelta_formula_A1A1 :
    ∀ m, m < 2 → gDelta 0 0 (m + 3) = gAct (gw1 0 0 m) (gRoot m) := by
  intro m hm; interval_cases m <;> gdelta_eval

theorem gDelta_formula_A2 :
    ∀ m, m < 3 → gDelta 1 1 (m + 3) = gAct (gw1 1 1 m) (gRoot m) := by
  intro m hm; interval_cases m <;> gdelta_eval

theorem gDelta_formula_B2 :
    ∀ m, m < 4 → gDelta 1 2 (m + 3) = gAct (gw1 1 2 m) (gRoot m) := by
  intro m hm; interval_cases m <;> gdelta_eval

theorem gDelta_formula_C2 :
    ∀ m, m < 4 → gDelta 2 1 (m + 3) = gAct (gw1 2 1 m) (gRoot m) := by
  intro m hm; interval_cases m <;> gdelta_eval

theorem gDelta_formula_G2 :
    ∀ m, m < 6 → gDelta 1 3 (m + 3) = gAct (gw1 1 3 m) (gRoot m) := by
  intro m hm; interval_cases m <;> gdelta_eval

theorem gDelta_formula_G2dual :
    ∀ m, m < 6 → gDelta 3 1 (m + 3) = gAct (gw1 3 1 m) (gRoot m) := by
  intro m hm; interval_cases m <;> gdelta_eval

theorem gDelta_period_A1A1 : ∀ m, gDelta 0 0 (m + 4) = gDelta 0 0 m :=
  gDelta_period_even 0 0 4 (by decide) (by gdelta_eval) (by gdelta_eval) (by gdelta_eval)

theorem gDelta_period_B2 : ∀ m, gDelta 1 2 (m + 6) = gDelta 1 2 m :=
  gDelta_period_even 1 2 6 (by decide) (by gdelta_eval) (by gdelta_eval) (by gdelta_eval)

theorem gDelta_period_C2 : ∀ m, gDelta 2 1 (m + 6) = gDelta 2 1 m :=
  gDelta_period_even 2 1 6 (by decide) (by gdelta_eval) (by gdelta_eval) (by gdelta_eval)

theorem gDelta_period_G2 : ∀ m, gDelta 1 3 (m + 8) = gDelta 1 3 m :=
  gDelta_period_even 1 3 8 (by decide) (by gdelta_eval) (by gdelta_eval) (by gdelta_eval)

theorem gDelta_period_G2dual : ∀ m, gDelta 3 1 (m + 8) = gDelta 3 1 m :=
  gDelta_period_even 3 1 8 (by decide) (by gdelta_eval) (by gdelta_eval) (by gdelta_eval)

theorem gDelta_A2_eq_deltaA2 (n : ℕ) : gDelta 1 1 n = deltaA2 (n : ℤ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 =>
      change gDelta 1 1 0 = deltaA2 (0 : ℤ)
      rw [show gDelta 1 1 0 = ![0, 1] by simp [gDelta.eq_1],
        show deltaA2 (0 : ℤ) = ![0, 1] by decide]
    | 1 =>
      change gDelta 1 1 1 = deltaA2 (1 : ℤ)
      rw [show gDelta 1 1 1 = ![-1, 0] by simp [gDelta.eq_2],
        show deltaA2 (1 : ℤ) = ![-1, 0] by decide]
    | 2 =>
      change gDelta 1 1 2 = deltaA2 (2 : ℤ)
      rw [show gDelta 1 1 2 = ![0, -1] by simp [gDelta.eq_3],
        show deltaA2 (2 : ℤ) = ![0, -1] by decide]
    | (n + 3) =>
      have ih1 : gDelta 1 1 (n + 1) = deltaA2 ((n + 1 : ℕ) : ℤ) := ih (n+1) (by omega)
      have ih2 : gDelta 1 1 (n + 2) = deltaA2 ((n + 2 : ℕ) : ℤ) := ih (n+2) (by omega)
      rw [gDelta.eq_4]
      have hcoe : (if (n + 2) % 2 = 1 then (1 : ℤ) else 1) = 1 := by split <;> rfl
      simp only [hcoe, one_mul, ih1, ih2]
      have hcast1 : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
      have hcast2 : ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 := by push_cast; ring
      have hcast3 : ((n + 3 : ℕ) : ℤ) = (n : ℤ) + 3 := by push_cast; ring
      rw [hcast1, hcast2, hcast3]
      have hrec := deltaA2_recurrence ((n : ℤ) + 2)
      have hpp : gPlusPart (deltaA2 ((n : ℤ) + 2)) =
          plusPart (deltaA2 ((n : ℤ) + 2)) := by
        funext i; rfl
      rw [hpp, ← hrec]
      rw [show (n : ℤ) + 2 + 1 = (n : ℤ) + 3 by ring,
        show (n : ℤ) + 2 - 1 = (n : ℤ) + 1 by ring]
      funext i
      simp only [Pi.sub_apply, Pi.add_apply]
      ring

theorem gDelta_period_A2 : ∀ m, gDelta 1 1 (m + 5) = gDelta 1 1 m := by
  intro m
  rw [gDelta_A2_eq_deltaA2 (m + 5), gDelta_A2_eq_deltaA2 m]
  have h := deltaA2_period (m : ℤ)
  simpa using h

end Cluster

namespace Cluster

open Matrix

def restrictMatrix {m n : ℕ} (e : Fin m → Fin n) (B : Matrix (Fin n) (Fin n) ℤ) :
    Matrix (Fin m) (Fin m) ℤ :=
  fun i j => B (e i) (e j)

theorem isSignSkewSymmetric_restrictMatrix {m n : ℕ} (e : Fin m → Fin n)
    (he : Function.Injective e) {B : Matrix (Fin n) (Fin n) ℤ}
    (h : IsSignSkewSymmetric B) : IsSignSkewSymmetric (restrictMatrix e B) := by
  intro i j
  have := h (e i) (e j)
  simpa [restrictMatrix] using this

theorem restrictMatrix_mutate {m n : ℕ} (e : Fin m → Fin n)
    (he : Function.Injective e) (B : Matrix (Fin n) (Fin n) ℤ) (k : Fin m) :
    restrictMatrix e (mutate B (e k)) = mutate (restrictMatrix e B) k := by
  ext i j
  by_cases hik : i = k
  · rw [hik]
    simp [restrictMatrix, mutate]
  · by_cases hjk : j = k
    · rw [hjk]
      simp [restrictMatrix, mutate, hik]
    · have h1 : e i ≠ e k := fun hc => hik (he hc)
      have h2 : e j ≠ e k := fun hc => hjk (he hc)
      simp [restrictMatrix, mutate, hik, hjk, h1, h2]

theorem isSkewSymmetrizable_restrictMatrix {m n : ℕ} (e : Fin m → Fin n)
    (he : Function.Injective e) {B : Matrix (Fin n) (Fin n) ℤ}
    (h : IsSkewSymmetrizable B) : IsSkewSymmetrizable (restrictMatrix e B) := by
  obtain ⟨d, hdpos, hd⟩ := h
  refine ⟨fun i => d (e i), fun i => hdpos (e i), ?_⟩
  intro i j
  simpa [restrictMatrix] using hd (e i) (e j)

def blockDiag {n₁ n₂ : ℕ} (B₁ : Matrix (Fin n₁) (Fin n₁) ℤ)
    (B₂ : Matrix (Fin n₂) (Fin n₂) ℤ) :
    Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℤ
  | Sum.inl i, Sum.inl j => B₁ i j
  | Sum.inr i, Sum.inr j => B₂ i j
  | _, _ => 0

theorem mutate_blockDiag_inl {n₁ n₂ : ℕ} (B₁ : Matrix (Fin n₁) (Fin n₁) ℤ)
    (B₂ : Matrix (Fin n₂) (Fin n₂) ℤ) (k : Fin n₁) :
    mutate (blockDiag B₁ B₂) (Sum.inl k) = blockDiag (mutate B₁ k) B₂ := by
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · by_cases hik : i = k
    · subst hik
      simp [blockDiag, mutate]
    · by_cases hjk : j = k
      · subst hjk
        simp [blockDiag, mutate, hik]
      · have h1 : (Sum.inl i : Fin n₁ ⊕ Fin n₂) ≠ Sum.inl k := fun hc => hik (Sum.inl.inj hc)
        have h2 : (Sum.inl j : Fin n₁ ⊕ Fin n₂) ≠ Sum.inl k := fun hc => hjk (Sum.inl.inj hc)
        simp [blockDiag, mutate, hik, hjk, h1, h2]
  · simp [blockDiag, mutate]
  · simp [blockDiag, mutate]
  · simp [blockDiag, mutate]

theorem mutate_blockDiag_inr {n₁ n₂ : ℕ} (B₁ : Matrix (Fin n₁) (Fin n₁) ℤ)
    (B₂ : Matrix (Fin n₂) (Fin n₂) ℤ) (k : Fin n₂) :
    mutate (blockDiag B₁ B₂) (Sum.inr k) = blockDiag B₁ (mutate B₂ k) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · simp [blockDiag, mutate]
  · simp [blockDiag, mutate]
  · simp [blockDiag, mutate]
  · by_cases hik : i = k
    · subst hik
      simp [blockDiag, mutate]
    · by_cases hjk : j = k
      · subst hjk
        simp [blockDiag, mutate, hik]
      · have h1 : (Sum.inr i : Fin n₁ ⊕ Fin n₂) ≠ Sum.inr k := fun hc => hik (Sum.inr.inj hc)
        have h2 : (Sum.inr j : Fin n₁ ⊕ Fin n₂) ≠ Sum.inr k := fun hc => hjk (Sum.inr.inj hc)
        simp [blockDiag, mutate, hik, hjk, h1, h2]

theorem isSignSkewSymmetric_blockDiag {n₁ n₂ : ℕ}
    {B₁ : Matrix (Fin n₁) (Fin n₁) ℤ} {B₂ : Matrix (Fin n₂) (Fin n₂) ℤ}
    (h₁ : IsSignSkewSymmetric B₁) (h₂ : IsSignSkewSymmetric B₂) :
    IsSignSkewSymmetric (blockDiag B₁ B₂) := by
  intro i j
  rcases i with i | i <;> rcases j with j | j
  · simpa [blockDiag] using h₁ i j
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · simpa [blockDiag] using h₂ i j

theorem isSkewSymmetrizable_blockDiag {n₁ n₂ : ℕ}
    {B₁ : Matrix (Fin n₁) (Fin n₁) ℤ} {B₂ : Matrix (Fin n₂) (Fin n₂) ℤ}
    (h₁ : IsSkewSymmetrizable B₁) (h₂ : IsSkewSymmetrizable B₂) :
    IsSkewSymmetrizable (blockDiag B₁ B₂) := by
  obtain ⟨d₁, hd₁pos, hd₁⟩ := h₁
  obtain ⟨d₂, hd₂pos, hd₂⟩ := h₂
  refine ⟨Sum.elim d₁ d₂, ?_, ?_⟩
  · intro i; rcases i with i | i
    · exact hd₁pos i
    · exact hd₂pos i
  · intro i j; rcases i with i | i <;> rcases j with j | j
    · simpa [blockDiag] using hd₁ i j
    · simp [blockDiag]
    · simp [blockDiag]
    · simpa [blockDiag] using hd₂ i j

end Cluster

namespace Cluster

open Matrix

variable {n : ℕ} {P : Type*} [CommGroup P] [NeZero n]

def treeAdj (l l' : List (Fin n)) : Prop :=
  ∃ k, l' = l ++ [k]

noncomputable def treeLabel (l' : List (Fin n)) : Fin n :=
  (l'.getLast?).getD default

noncomputable def treePatternData (B₀ : Matrix (Fin n) (Fin n) ℤ)
    (hB : IsSkewSymmetrizable B₀) : ExchangePatternData (List (Fin n)) n P where
  adj := treeAdj
  label _ l' := treeLabel l'
  B l := mutateList B₀ l
  coeff _ _ := 1
  signSkew l := mutateList_isSignSkewSymmetric l B₀ hB
  mutate_adj := by
    rintro l l' ⟨k, rfl⟩
    have hlabel : treeLabel (l ++ [k]) = k := by
      simp [treeLabel, List.getLast?_append]
    rw [hlabel, mutateList_append]
    simp [mutateList]
  coeff_rel := by
    intro t₁ t₂ t₃ t₄ i j hij h1 h2 h3 h4 h5 h6
    simp [coeffRelationAt]

theorem corollary_5_9_trivial (B₀ : Matrix (Fin n) (Fin n) ℤ)
    (hB : IsSkewSymmetrizable B₀) :
    (∀ (t : List (Fin n)) (j : Fin n),
        (patternMonomial (treePatternData (P := P) B₀ hB) t j).NotContains j) ∧
      (∀ ⦃t t' : List (Fin n)⦄ ⦃i j : Fin n⦄,
        (treePatternData (P := P) B₀ hB).adj t t' →
        (treePatternData (P := P) B₀ hB).label t t' = j →
        (patternMonomial (treePatternData (P := P) B₀ hB) t j).Contains i →
        (patternMonomial (treePatternData (P := P) B₀ hB) t' j).NotContains i) ∧
      (∀ ⦃t₁ t₂ t₃ : List (Fin n)⦄ ⦃i j : Fin n⦄, i ≠ j →
        (treePatternData (P := P) B₀ hB).adj t₁ t₂ →
        (treePatternData (P := P) B₀ hB).label t₁ t₂ = i →
        (treePatternData (P := P) B₀ hB).adj t₂ t₃ →
        (treePatternData (P := P) B₀ hB).label t₂ t₃ = j →
        ((patternMonomial (treePatternData (P := P) B₀ hB) t₁ i).Contains j ↔
          (patternMonomial (treePatternData (P := P) B₀ hB) t₂ j).Contains i)) ∧
      (∀ (t₁ t₂ t₃ t₄ : List (Fin n)) (i j : Fin n), i ≠ j →
        (treePatternData (P := P) B₀ hB).adj t₁ t₂ →
        (treePatternData (P := P) B₀ hB).label t₁ t₂ = i →
        (treePatternData (P := P) B₀ hB).adj t₂ t₃ →
        (treePatternData (P := P) B₀ hB).label t₂ t₃ = j →
        (treePatternData (P := P) B₀ hB).adj t₃ t₄ →
        (treePatternData (P := P) B₀ hB).label t₃ t₄ = i →
        axiom27At ((treePatternData (P := P) B₀ hB).B t₁)
          ((treePatternData (P := P) B₀ hB).coeff t₁ i)
          ((treePatternData (P := P) B₀ hB).coeff t₂ i)
          ((treePatternData (P := P) B₀ hB).coeff t₃ i)
          ((treePatternData (P := P) B₀ hB).coeff t₄ i)
          ((treePatternData (P := P) B₀ hB).coeff t₂ j)
          ((treePatternData (P := P) B₀ hB).coeff t₃ j) i j) :=
  pattern_axioms (treePatternData (P := P) B₀ hB)

end Cluster

namespace Cluster

variable {n : ℕ} {P : Type*} [CommGroup P] [NeZero n]

theorem treeAdj_length_succ {first second : List (Fin n)}
    (hadj : treeAdj first second) :
    second.length = first.length + 1 := by
  obtain ⟨label, rfl⟩ := hadj
  simp

theorem treeAdj_irrefl (path : List (Fin n)) :
    ¬ treeAdj path path := by
  intro hadj
  have hlength := treeAdj_length_succ hadj
  omega

end Cluster


namespace Cluster

variable {n : ℕ} {P : Type*} [CommGroup P] [NeZero n]

theorem treeAdj_asymm {first second : List (Fin n)}
    (hadj : treeAdj first second) : ¬ treeAdj second first := by
  intro hreverse
  have hfirst := treeAdj_length_succ hadj
  have hsecond := treeAdj_length_succ hreverse
  omega

end Cluster
