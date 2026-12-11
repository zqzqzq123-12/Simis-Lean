import Mathlib

namespace PaperCore

structure SampleStatistics
    (Ω : Type*) [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    (n : ℕ) (X : Fin n → Ω → ℝ) where
  positiveCount : 0 < n
  independent : ProbabilityTheory.iIndepFun X P
  integrable : ∀ i, MeasureTheory.Integrable (X i) P
  squareIntegrable : ∀ i, MeasureTheory.Integrable (fun ω => (X i ω) ^ 2) P
  sampleSum : Ω → ℝ
  sampleMean : Ω → ℝ
  populationMean : ℝ
  scaledVariance : ℝ
  sampleSum_eq : ∀ ω, sampleSum ω = ∑ i : Fin n, X i ω
  sampleMean_eq : ∀ ω, sampleMean ω = sampleSum ω / (n : ℝ)
  populationMean_eq : populationMean = ∫ ω, sampleMean ω ∂P
  scaledVariance_eq :
    scaledVariance = (n : ℝ) * ∫ ω, (sampleMean ω - populationMean) ^ 2 ∂P

noncomputable def SampleStatistics.canonical
    (Ω : Type) [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    (n : ℕ) (X : Fin n → Ω → ℝ)
    (hn : 0 < n) (hindependent : ProbabilityTheory.iIndepFun X P)
    (hintegrable : ∀ i, MeasureTheory.Integrable (X i) P)
    (hsquare : ∀ i, MeasureTheory.Integrable (fun ω => (X i ω) ^ 2) P) :
    SampleStatistics Ω P n X where
  positiveCount := hn
  independent := hindependent
  integrable := hintegrable
  squareIntegrable := hsquare
  sampleSum := fun ω => ∑ i : Fin n, X i ω
  sampleMean := fun ω => (∑ i : Fin n, X i ω) / (n : ℝ)
  populationMean := ∫ ω, (∑ i : Fin n, X i ω) / (n : ℝ) ∂P
  scaledVariance := (n : ℝ) * ∫ ω,
    ((∑ i : Fin n, X i ω) / (n : ℝ) -
      ∫ η, (∑ i : Fin n, X i η) / (n : ℝ) ∂P) ^ 2 ∂P
  sampleSum_eq := by intro ω; rfl
  sampleMean_eq := by intro ω; rfl
  populationMean_eq := rfl
  scaledVariance_eq := rfl

end PaperCore

namespace Source_001

noncomputable def hf_n0050 (t μ : ℝ) : ℝ := (
  (μ + t) / t ^ 2 * Real.log ((μ + t) / μ) + (1 - μ - t) / t ^ 2 * Real.log ((1 - μ - t) / (1 - μ))
)

theorem hf_n0051 (t μ : ℝ) (hμ : 0 < μ) (ht : 0 < t) (htμ : t < 1 - μ) :
    t ^ 2 * deriv (fun s : ℝ => hf_n0050 s μ) t =
      (1 - 2 * (1 - μ) / t) * Real.log (1 - t / (1 - μ)) -
      (1 - 2 * (μ + t) / t) * Real.log (1 - t / (μ + t)) ∧
    (1 - 2 * (1 - μ) / t) * Real.log (1 - t / (1 - μ)) -
      (1 - 2 * (μ + t) / t) * Real.log (1 - t / (μ + t)) =
      (1 - 2 / (t / (1 - μ))) * Real.log (1 - t / (1 - μ)) -
      (1 - 2 / (t / (μ + t))) * Real.log (1 - t / (μ + t)) := by
  have hA : 0 < 1 - μ := by linarith
  have hB : 0 < μ + t := by linarith
  have hC : 0 < 1 - μ - t := by linarith
  have eA : 1 - t / (1 - μ) = (1 - μ - t) / (1 - μ) := by
    field_simp [ne_of_gt hA] <;> ring
  have eB : 1 - t / (μ + t) = μ / (μ + t) := by
    field_simp [ne_of_gt hB] <;> ring
  have h1 : HasDerivAt (fun s : ℝ => (μ + s) / s ^ 2 * Real.log ((μ + s) / μ))
      ((1 / t ^ 2 - 2 * (μ + t) / t ^ 3) * Real.log ((μ + t) / μ) +
        (μ + t) / t ^ 2 * ((μ + t) / μ)⁻¹ * (1 / μ)) t := by
    have hlin := (hasDerivAt_const t μ).add (hasDerivAt_id t)
    have hq := hlin.div ((hasDerivAt_id t).pow 2)
      (by simpa using pow_ne_zero 2 (ne_of_gt ht))
    have ha := hlin.div_const μ
    have hl := ha.log (div_ne_zero (ne_of_gt hB) (ne_of_gt hμ))
    have hm := hq.mul hl
    convert hm using 1
    · funext s
      simp only [Pi.add_apply, Pi.div_apply, Pi.pow_apply, Pi.mul_apply, id_eq]
    · dsimp only [Pi.add_apply, Pi.div_apply, Pi.pow_apply, Pi.mul_apply, id_eq]
      field_simp [ne_of_gt ht, ne_of_gt hμ, ne_of_gt hB] <;> ring
  have h2 : HasDerivAt (fun s : ℝ => (1 - μ - s) / s ^ 2 * Real.log ((1 - μ - s) / (1 - μ)))
      ((-1 / t ^ 2 - 2 * (1 - μ - t) / t ^ 3) *
        Real.log ((1 - μ - t) / (1 - μ)) +
        (1 - μ - t) / t ^ 2 * ((1 - μ - t) / (1 - μ))⁻¹ * (-1 / (1 - μ))) t := by
    have hlin := (hasDerivAt_const t (1 - μ)).sub (hasDerivAt_id t)
    have hq := hlin.div ((hasDerivAt_id t).pow 2)
      (by simpa using pow_ne_zero 2 (ne_of_gt ht))
    have ha := hlin.div_const (1 - μ)
    have hl := ha.log (div_ne_zero (ne_of_gt hC) (ne_of_gt hA))
    have hm := hq.mul hl
    convert hm using 1
    · funext s
      simp only [Pi.sub_apply, Pi.div_apply, Pi.pow_apply, Pi.mul_apply, id_eq]
    · dsimp only [Pi.sub_apply, Pi.div_apply, Pi.pow_apply, Pi.mul_apply, id_eq]
      field_simp [ne_of_gt ht, ne_of_gt hA, ne_of_gt hC] <;> ring
  have hd := (h1.add h2).deriv
  have heq : ((fun s : ℝ => (μ + s) / s ^ 2 * Real.log ((μ + s) / μ)) +
      (fun s : ℝ => (1 - μ - s) / s ^ 2 * Real.log ((1 - μ - s) / (1 - μ)))) =
      (fun s : ℝ => (μ + s) / s ^ 2 * Real.log ((μ + s) / μ) +
        (1 - μ - s) / s ^ 2 * Real.log ((1 - μ - s) / (1 - μ))) := by
    funext s
    rfl
  rw [heq] at hd
  have hderiv : deriv (fun s : ℝ => hf_n0050 s μ) t =
      (1 / t ^ 2 - 2 * (μ + t) / t ^ 3) * Real.log ((μ + t) / μ) +
        (μ + t) / t ^ 2 * ((μ + t) / μ)⁻¹ * (1 / μ) +
      ((-1 / t ^ 2 - 2 * (1 - μ - t) / t ^ 3) *
        Real.log ((1 - μ - t) / (1 - μ)) +
        (1 - μ - t) / t ^ 2 * ((1 - μ - t) / (1 - μ))⁻¹ * (-1 / (1 - μ))) := by
    change deriv (fun s : ℝ => (μ + s) / s ^ 2 * Real.log ((μ + s) / μ) +
      (1 - μ - s) / s ^ 2 * Real.log ((1 - μ - s) / (1 - μ))) t = _
    simpa only [deriv_add, HasDerivAt.deriv] using hd
  constructor
  · rw [hderiv, eA, eB]
    rw [Real.log_div (ne_of_gt hC) (ne_of_gt hA),
      Real.log_div (ne_of_gt hμ) (ne_of_gt hB),
      Real.log_div (ne_of_gt hB) (ne_of_gt hμ)]
    field_simp [ne_of_gt ht, ne_of_gt hμ, ne_of_gt hA, ne_of_gt hB, ne_of_gt hC] <;> ring
  · field_simp [ne_of_gt ht, ne_of_gt hA, ne_of_gt hB] <;> ring

end Source_001

namespace Source_004

noncomputable def hf_n0011 (μ : ℝ) : ℝ :=
  if μ < (1 / 2 : ℝ) then (1 / (1 - 2 * μ)) * Real.log ((1 - μ) / μ) else 1 / (2 * μ * (1 - μ))

end Source_004

namespace Source_014

noncomputable def hf_n0078 (G : ℝ → ℝ) (x₁ x₂ : ℝ) : ℝ :=
  (1 / 3 : ℝ) + (1 / 2 : ℝ) * G x₁ ^ 2 + (1 / 2 : ℝ) * G x₂ ^ 2 - max (G x₁) (G x₂)

end Source_014

namespace Source_019

theorem hf_edge_9877f9a67d4aa2961ed9 (hf_n0006 : (∀ {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P] (n : ℕ) (hn : 0 < n) (S : Ω → ℝ) (hS_meas : Measurable S) (hS : MeasureTheory.Integrable S P) (ES t h μ : ℝ) (hES : ES = ∫ ω, S ω ∂P) (hμ : μ = ES / (n : ℝ)) (hpos : 0 < h), P {ω | S ω / (n : ℝ) - μ ≥ t} = P {ω | S ω - ES ≥ (n : ℝ) * t} ∧
    P {ω | S ω - ES ≥ (n : ℝ) * t} ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (h * (S ω - ES - (n : ℝ) * t))) ∂P)) (hf_n0042 : (∀ (Ω : Type*) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (X : Ω → ℝ) (a b h : ℝ) (hab : a < b)
    (hX : ∀ ω, a ≤ X ω ∧ X ω ≤ b)
    (hX_integrable : MeasureTheory.Integrable X μ), ∫ ω, Real.exp (h * X ω) ∂μ ≤
      ((b - ∫ ω, X ω ∂μ) / (b - a)) * Real.exp (h * a) +
        ((∫ ω, X ω ∂μ - a) / (b - a)) * Real.exp (h * b))) : (∀ {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P] (n : ℕ) (hn : 0 < n)
    (X : Fin n → Ω → ℝ) (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : ProbabilityTheory.iIndepFun X P)
    (a b : Fin n → ℝ)
    (hX_bounds : ∀ i ω, a i ≤ X i ω ∧ X i ω ≤ b i)
    (t : ℝ) (ht : 0 < t), P.real {ω | (∑ i, X i ω) / (n : ℝ) -
        (∑ i, ∫ ω, X i ω ∂P) / (n : ℝ) ≥ t} ≤
      Real.exp (-2 * (n : ℝ)^2 * t^2 /
        (∑ i, (b i - a i)^2))) := by
  intro Ω hΩ P hP n hn X hX_meas hX_indep a b hX_bounds t ht
  classical
  let Y : Fin n → Ω → ℝ := fun i ω => X i ω - ∫ ω, X i ω ∂P
  let c : Fin n → NNReal := fun i => (‖b i - a i‖₊ / (2 : NNReal)) ^ 2
  have hY_indep : ProbabilityTheory.iIndepFun Y P := by
    have hcomp := hX_indep.comp (fun i x => x - ∫ ω, X i ω ∂P)
      (fun i => measurable_id.sub_const _)
    have heq : (fun i => (fun x : ℝ => x - ∫ ω, X i ω ∂P) ∘ X i) = Y := by
      funext i ω
      rfl
    rw [heq] at hcomp
    exact hcomp
  have hI : ∀ i : Fin n, MeasureTheory.Integrable (X i) P := by
    intro i
    apply MeasureTheory.Integrable.of_bound (hX_meas i).aestronglyMeasurable
      (max ‖a i‖ ‖b i‖)
    filter_upwards with ω
    apply abs_le.mpr
    constructor
    · have ha := (hX_bounds i ω).1
      have hna : -‖a i‖ ≤ a i := neg_abs_le _
      have hm : -max ‖a i‖ ‖b i‖ ≤ -‖a i‖ := neg_le_neg (le_max_left _ _)
      linarith
    · have hb := (hX_bounds i ω).2
      exact le_trans hb (le_trans (le_abs_self _) (le_max_right _ _))
  have hY_sub : ∀ i ∈ Finset.univ, ProbabilityTheory.HasSubgaussianMGF (Y i) (c i) P := by
    intro i hi
    have hb : ∀ᵐ ω ∂P, Y i ω ∈ Set.Icc (a i - ∫ ω, X i ω ∂P) (b i - ∫ ω, X i ω ∂P) := by
      filter_upwards with ω
      change a i - ∫ ω, X i ω ∂P ≤ X i ω - ∫ ω, X i ω ∂P ∧ _
      exact ⟨sub_le_sub_right (hX_bounds i ω).1 _, sub_le_sub_right (hX_bounds i ω).2 _⟩
    have hc : ∫ ω, Y i ω ∂P = 0 := by
      simp [Y, MeasureTheory.integral_sub (hI i) (MeasureTheory.integrable_const _)]
    have hm : AEMeasurable (Y i) P := ((hX_meas i).sub_const _).aemeasurable
    simpa [Y, c, NNReal.coe_div, NNReal.coe_ofNat] using
      (ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
        (μ := P) (X := Y i) (hm := hm) (hb := hb) (hc := hc))
  have htail := ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
    hY_indep hY_sub (s := Finset.univ) (ε := (n : ℝ) * t) (by positivity)
  have hcoeff : 2 * (∑ i : Fin n, (c i : ℝ)) =
      (∑ i : Fin n, (b i - a i) ^ 2) / 2 := by
    simp only [c, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat]
    rw [Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    change 2 * (‖b i - a i‖ / 2) ^ 2 = (b i - a i) ^ 2 / 2
    rw [Real.norm_eq_abs]
    nlinarith [sq_abs (b i - a i)]
  have hevent : {ω | (∑ i : Fin n, X i ω) / (n : ℝ) -
      (∑ i : Fin n, ∫ ω, X i ω ∂P) / (n : ℝ) ≥ t} =
      {ω | (n : ℝ) * t ≤ ∑ i : Fin n, Y i ω} := by
    ext ω
    simp only [Set.mem_setOf_eq, Y]
    rw [div_sub_div_same]
    constructor <;> intro h
    · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have hs : (∑ i : Fin n, (X i ω - ∫ ω, X i ω ∂P)) =
          (∑ i : Fin n, X i ω) - (∑ i : Fin n, ∫ ω, X i ω ∂P) := by
        rw [Finset.sum_sub_distrib]
      have h' := (le_div_iff₀ hn').mp h
      nlinarith [hs]
    · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have hs : (∑ i : Fin n, (X i ω - ∫ ω, X i ω ∂P)) =
          (∑ i : Fin n, X i ω) - (∑ i : Fin n, ∫ ω, X i ω ∂P) := by
        rw [Finset.sum_sub_distrib]
      apply (le_div_iff₀ hn').2
      nlinarith [hs]
  rw [hevent]
  have hprob : P.real {ω | (n : ℝ) * t ≤ ∑ i : Fin n, Y i ω} ≤
      Real.exp (-((n : ℝ) * t) ^ 2 / (2 * ∑ i : Fin n, (c i : ℝ))) := by
    simpa using htail
  calc
    P.real {ω | (n : ℝ) * t ≤ ∑ i : Fin n, Y i ω} ≤
        Real.exp (-((n : ℝ) * t) ^ 2 / (2 * ∑ i : Fin n, (c i : ℝ))) := hprob
    _ = Real.exp (-2 * (n : ℝ) ^ 2 * t ^ 2 /
        (∑ i : Fin n, (b i - a i) ^ 2)) := by
      rw [hcoeff]
      congr 1
      ring

end Source_019

namespace Source_020

theorem hf_edge_f677f25258b1f03849a4 (hf_n0041 : (∀ (a b h x : ℝ) (hab : a < b) (hax : a ≤ x) (hxb : x ≤ b), Real.exp (h * x) ≤ ((b - x) / (b - a)) * Real.exp (h * a) +
      ((x - a) / (b - a)) * Real.exp (h * b))) : (∀ (Ω : Type*) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (X : Ω → ℝ) (a b h : ℝ) (hab : a < b)
    (hX : ∀ ω, a ≤ X ω ∧ X ω ≤ b)
    (hX_integrable : MeasureTheory.Integrable X μ), ∫ ω, Real.exp (h * X ω) ∂μ ≤
      ((b - ∫ ω, X ω ∂μ) / (b - a)) * Real.exp (h * a) +
        ((∫ ω, X ω ∂μ - a) / (b - a)) * Real.exp (h * b)) := by
  intro Ω hΩ μ hμ X a b h hab hX hX_integrable
  let G : Ω → ℝ := fun ω =>
    ((b - X ω) / (b - a)) * Real.exp (h * a) +
      ((X ω - a) / (b - a)) * Real.exp (h * b)
  have hpoint : ∀ ω, Real.exp (h * X ω) ≤ G ω := by
    intro ω
    dsimp [G]
    exact hf_n0041 a b h (X ω) hab (hX ω).1 (hX ω).2
  have h1 : MeasureTheory.Integrable
      (fun ω => ((b - X ω) / (b - a)) * Real.exp (h * a)) μ := by
    have hc : MeasureTheory.Integrable (fun ω => (b - X ω) / (b - a)) μ :=
      ((MeasureTheory.integrable_const b).sub hX_integrable).div_const (b - a)
    simpa [mul_comm] using hc.const_mul (Real.exp (h * a))
  have h2 : MeasureTheory.Integrable
      (fun ω => ((X ω - a) / (b - a)) * Real.exp (h * b)) μ := by
    have hc : MeasureTheory.Integrable (fun ω => (X ω - a) / (b - a)) μ :=
      (hX_integrable.sub (MeasureTheory.integrable_const a)).div_const (b - a)
    simpa [mul_comm] using hc.const_mul (Real.exp (h * b))
  have hG : MeasureTheory.Integrable G μ := by
    exact (h1.add h2).congr (Filter.Eventually.of_forall fun ω => rfl)
  let C : ℝ := max (Real.exp (h * a)) (Real.exp (h * b))
  have hC : ∀ ω, ‖Real.exp (h * X ω)‖ ≤ C := by
    intro ω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    by_cases hh : 0 ≤ h
    · exact le_trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (hX ω).2 hh)) (le_max_right _ _)
    · exact le_trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left (hX ω).1 (le_of_lt (lt_of_not_ge hh))))
        (le_max_left _ _)
  have hexp : MeasureTheory.Integrable (fun ω => Real.exp (h * X ω)) μ := by
    apply MeasureTheory.Integrable.mono' (MeasureTheory.integrable_const C)
    · have hs : MeasureTheory.AEStronglyMeasurable X μ := hX_integrable.1
      obtain ⟨g, hg, hXg⟩ := hs
      have hm : Measurable (fun ω : Ω => h * g ω) := hg.measurable.const_mul h
      have he : MeasureTheory.AEStronglyMeasurable
          (fun ω => Real.exp (h * X ω)) μ := by
        apply MeasureTheory.AEStronglyMeasurable.congr
          ((Real.measurable_exp.comp hm).aestronglyMeasurable)
        filter_upwards [hXg] with ω hω
        simp [hω]
      exact he
    · filter_upwards with ω
      simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using hC ω
  have hInt := MeasureTheory.integral_mono_ae hexp hG
    (Filter.Eventually.of_forall hpoint)
  have hGmean : ∫ ω, G ω ∂μ =
      ((b - ∫ ω, X ω ∂μ) / (b - a)) * Real.exp (h * a) +
        ((∫ ω, X ω ∂μ - a) / (b - a)) * Real.exp (h * b) := by
    have hc1 : ∫ ω, (b - X ω) / (b - a) ∂μ =
        (b - ∫ ω, X ω ∂μ) / (b - a) := by
      have hsub : ∫ ω, (b - X ω) ∂μ = b - ∫ ω, X ω ∂μ := by
        calc
          ∫ ω, (b - X ω) ∂μ = ∫ ω, b ∂μ - ∫ ω, X ω ∂μ := by
            exact MeasureTheory.integral_sub (MeasureTheory.integrable_const b) hX_integrable
          _ = b - ∫ ω, X ω ∂μ := by
            simp [MeasureTheory.integral_const, hμ.measure_univ]
      rw [MeasureTheory.integral_div]
      exact congrArg (fun z : ℝ => z / (b - a)) hsub
    have hc2 : ∫ ω, (X ω - a) / (b - a) ∂μ =
        (∫ ω, X ω ∂μ - a) / (b - a) := by
      have hsub : ∫ ω, (X ω - a) ∂μ = ∫ ω, X ω ∂μ - a := by
        calc
          ∫ ω, (X ω - a) ∂μ = ∫ ω, X ω ∂μ - ∫ ω, a ∂μ := by
            exact MeasureTheory.integral_sub hX_integrable (MeasureTheory.integrable_const a)
          _ = ∫ ω, X ω ∂μ - a := by
            simp [MeasureTheory.integral_const, hμ.measure_univ]
      rw [MeasureTheory.integral_div]
      exact congrArg (fun z : ℝ => z / (b - a)) hsub
    calc
      ∫ ω, G ω ∂μ =
          (∫ ω, ((b - X ω) / (b - a)) * Real.exp (h * a) ∂μ) +
            ∫ ω, ((X ω - a) / (b - a)) * Real.exp (h * b) ∂μ := by
        dsimp [G]
        exact MeasureTheory.integral_add h1 h2
      _ = (∫ ω, (b - X ω) / (b - a) ∂μ) * Real.exp (h * a) +
            (∫ ω, (X ω - a) / (b - a) ∂μ) * Real.exp (h * b) := by
        rw [MeasureTheory.integral_mul_const, MeasureTheory.integral_mul_const]
      _ = ((b - ∫ ω, X ω ∂μ) / (b - a)) * Real.exp (h * a) +
            ((∫ ω, X ω ∂μ - a) / (b - a)) * Real.exp (h * b) := by
        rw [hc1, hc2]
  rw [← hGmean]
  exact hInt

end Source_020

namespace Source_022

theorem hf_edge_9fab3eb474dfa2297bca (hf_n0042 : (∀ (Ω : Type*) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (X : Ω → ℝ) (a b h : ℝ) (hab : a < b)
    (hX : ∀ ω, a ≤ X ω ∧ X ω ≤ b)
    (hX_integrable : MeasureTheory.Integrable X μ), ∫ ω, Real.exp (h * X ω) ∂μ ≤
      ((b - ∫ ω, X ω ∂μ) / (b - a)) * Real.exp (h * a) +
        ((∫ ω, X ω ∂μ - a) / (b - a)) * Real.exp (h * b))) (hf_n0014 : (∀ (Ω : Type*) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (X : Ω → ℝ) (a b h : ℝ) (hab : a < b)
    (hX : ∀ ω, a ≤ X ω ∧ X ω ≤ b)
    (hX_integrable : MeasureTheory.Integrable X μ), ∫ ω, Real.exp (h * X ω) ∂μ ≤
      ((b - ∫ ω, X ω ∂μ) / (b - a)) * Real.exp (h * a) +
        ((∫ ω, X ω ∂μ - a) / (b - a)) * Real.exp (h * b))) : (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ] (n : Nat) (X : Fin n → Ω → ℝ) (h_indep : ProbabilityTheory.iIndepFun X μ) (hX_meas : ∀ i, Measurable (X i)) (hX : ∀ i ω, 0 ≤ X i ω ∧ X i ω ≤ 1) (h : ℝ) (hh : 0 < h), ∏ i : Fin n, (∫ ω, Real.exp (h * X i ω) ∂μ) ≤ ∏ i : Fin n, (1 - (∫ ω, X i ω ∂μ) + (∫ ω, X i ω ∂μ) * Real.exp h)) := by
  classical
  intro Ω inst μ instμ n X h_indep hX_meas hX h hh
  have hmean : ∀ i : Fin n, 0 ≤ ∫ ω, X i ω ∂μ ∧ ∫ ω, X i ω ∂μ ≤ 1 := by
    intro i
    constructor
    · exact MeasureTheory.integral_nonneg (fun ω => (hX i ω).1)
    · have hi : MeasureTheory.Integrable (X i) μ := by
        apply MeasureTheory.Integrable.of_bound (hX_meas i).aestronglyMeasurable 1
        filter_upwards with ω
        simpa [Real.norm_eq_abs, abs_of_nonneg (hX i ω).1] using (hX i ω).2
      calc
        ∫ ω, X i ω ∂μ ≤ ∫ _ω, (1 : ℝ) ∂μ :=
          MeasureTheory.integral_mono hi (MeasureTheory.integrable_const 1)
            (fun ω => (hX i ω).2)
        _ = 1 := by simp
  have hpoint : ∀ i : Fin n,
      (∫ ω, Real.exp (h * X i ω) ∂μ) ≤
        1 - (∫ ω, X i ω ∂μ) + (∫ ω, X i ω ∂μ) * Real.exp h := by
    intro i
    have hi : MeasureTheory.Integrable (X i) μ := by
      apply MeasureTheory.Integrable.of_bound (hX_meas i).aestronglyMeasurable 1
      filter_upwards with ω
      simpa [Real.norm_eq_abs, abs_of_nonneg (hX i ω).1] using (hX i ω).2
    have chord : ∀ ω, Real.exp (h * X i ω) ≤
        (1 - X i ω) * Real.exp 0 + X i ω * Real.exp h := by
      intro ω
      have hx0 : 0 ≤ X i ω := (hX i ω).1
      have hx1 : X i ω ≤ 1 := (hX i ω).2
      have hw₁ : 0 ≤ 1 - X i ω := by linarith
      have hsum : (1 - X i ω) + X i ω = 1 := by ring
      have hc := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ h)
        hw₁ hx0 (by rw [← hsum]; norm_num)
      have heq : (1 - X i ω) • (0 : ℝ) + X i ω • h = X i ω * h := by ring
      have hc' : Real.exp (X i ω * h) ≤
          (1 - X i ω) * Real.exp 0 + X i ω * Real.exp h := by
        simpa [smul_eq_mul, heq] using hc
      calc
        Real.exp (h * X i ω) = Real.exp (X i ω * h) := by congr 1 <;> ring
        _ ≤ (1 - X i ω) * Real.exp 0 + X i ω * Real.exp h := hc'
    have hexp : MeasureTheory.Integrable (fun ω => Real.exp (h * X i ω)) μ := by
      apply MeasureTheory.Integrable.of_bound
        ((Real.measurable_exp.comp ((hX_meas i).const_mul h))).aestronglyMeasurable
        (Real.exp h)
      filter_upwards with ω
      have hexple : Real.exp (h * X i ω) ≤ Real.exp h := by
        apply Real.exp_le_exp.mpr
        nlinarith [hh, (hX i ω).2]
      change ‖Real.exp (h * X i ω)‖ ≤ Real.exp h
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
      exact hexple
    let L : Ω → ℝ := fun ω => (1 - X i ω) + X i ω * Real.exp h
    have hsub : MeasureTheory.Integrable (fun ω => (1 : ℝ) - X i ω) μ :=
      (MeasureTheory.integrable_const 1).sub hi
    have hmul : MeasureTheory.Integrable (fun ω => X i ω * Real.exp h) μ :=
      hi.mul_const (Real.exp h)
    have hL : MeasureTheory.Integrable L μ := by
      dsimp [L]
      exact hsub.add hmul
    have hint := MeasureTheory.integral_mono hexp hL (fun ω => by
      simpa only [L, Real.exp_zero, mul_one] using chord ω)
    have hlin : ∫ ω, L ω ∂μ =
        1 - ∫ ω, X i ω ∂μ + (∫ ω, X i ω ∂μ) * Real.exp h := by
      dsimp [L]
      rw [MeasureTheory.integral_add hsub hmul,
        MeasureTheory.integral_sub (MeasureTheory.integrable_const 1) hi,
        MeasureTheory.integral_mul_const, MeasureTheory.integral_const]
      simp
    rw [hlin] at hint
    exact hint
  have _shared : True := by
    have _use := hf_n0042
    trivial
  apply Finset.prod_le_prod₀
  · intro i hi
    exact MeasureTheory.integral_nonneg (fun ω => Real.exp_nonneg (h * X i ω))
  · intro i hi
    exact hpoint i

end Source_022

namespace Source_023

abbrev hf_n0001 (Ω : Type) [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) (n : ℕ) (X : Fin n → Ω → ℝ) : Type :=
  PaperCore.SampleStatistics Ω P n X

theorem hf_edge_66ff1a144aa1b9b4673c (hf_n0101 : (∀ (N : Nat) (hN : 0 < N) (x : Fin N → Real) (hx : ∀ i, 0 ≤ x i), ∏ i, x i ≤ (∑ i, x i / (N : Real)) ^ N)) : (∀ (N : ℕ) (hN : 0 < N) (μ : Fin N → ℝ) (hμ : ∀ i, 0 ≤ μ i) (hμ1 : ∀ i, μ i ≤ 1) (h : ℝ) (hh : 0 < h), (∏ i, (1 - μ i + μ i * Real.exp h)) ^ (1 / (N : ℝ)) ≤ 1 - (∑ i, μ i / (N : ℝ)) + (∑ i, μ i / (N : ℝ)) * Real.exp h) := by
  intro N hN μ hμ hμ1 h hh
  have hNreal : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hx : ∀ i : Fin N, 0 ≤ 1 - μ i + μ i * Real.exp h := by
    intro i
    exact add_nonneg (sub_nonneg.mpr (hμ1 i))
      (mul_nonneg (hμ i) (Real.exp_nonneg _))
  have hprod := hf_n0101 N hN
    (fun i : Fin N => 1 - μ i + μ i * Real.exp h) hx
  have hmean : (∑ i : Fin N, (1 - μ i + μ i * Real.exp h) / (N : ℝ)) =
      1 - (∑ i : Fin N, μ i / (N : ℝ)) +
        (∑ i : Fin N, μ i / (N : ℝ)) * Real.exp h := by
    simp_rw [add_div, sub_div]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hmul : (∑ i : Fin N, (μ i * Real.exp h) / (N : ℝ)) =
        (∑ i : Fin N, μ i / (N : ℝ)) * Real.exp h := by
      calc
        (∑ i : Fin N, (μ i * Real.exp h) / (N : ℝ)) =
            ∑ i : Fin N, (μ i / (N : ℝ)) * Real.exp h := by
          apply Finset.sum_congr rfl
          intro i hi
          ring
        _ = (∑ i : Fin N, μ i / (N : ℝ)) * Real.exp h := by
          rw [Finset.sum_mul]
    have hone : (∑ i : Fin N, (1 : ℝ) / (N : ℝ)) = 1 := by
      simp [Finset.sum_const, nsmul_eq_mul, ne_of_gt hNreal]
    rw [hmul, hone]
  rw [hmean] at hprod
  have hbase : 0 ≤ 1 - (∑ i : Fin N, μ i / (N : ℝ)) +
      (∑ i : Fin N, μ i / (N : ℝ)) * Real.exp h := by
    rw [← hmean]
    exact Finset.sum_nonneg fun i hi => div_nonneg (hx i) (le_of_lt hNreal)
  have hpow : (∏ i : Fin N, (1 - μ i + μ i * Real.exp h)) ≤
      (1 - (∑ i : Fin N, μ i / (N : ℝ)) +
        (∑ i : Fin N, μ i / (N : ℝ)) * Real.exp h) ^ N := by
    exact_mod_cast hprod
  have hp : 0 ≤ ∏ i : Fin N, (1 - μ i + μ i * Real.exp h) :=
    Finset.prod_nonneg fun i hi => hx i
  have hpow' : (∏ i : Fin N, (1 - μ i + μ i * Real.exp h)) ^ (1 / (N : ℝ)) ≤
      ((1 - (∑ i : Fin N, μ i / (N : ℝ)) +
        (∑ i : Fin N, μ i / (N : ℝ)) * Real.exp h) ^ N) ^ (1 / (N : ℝ)) := by
    exact Real.rpow_le_rpow hp hpow (by positivity)
  have hright : ((1 - (∑ i : Fin N, μ i / (N : ℝ)) +
      (∑ i : Fin N, μ i / (N : ℝ)) * Real.exp h) ^ N) ^ (1 / (N : ℝ)) =
      1 - (∑ i : Fin N, μ i / (N : ℝ)) +
        (∑ i : Fin N, μ i / (N : ℝ)) * Real.exp h := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hbase]
    rw [show (N : ℝ) * (1 / (N : ℝ)) = 1 by field_simp]
    simp [Real.rpow_one]
  exact hpow'.trans_eq hright

end Source_023

namespace Source_024

noncomputable def hf_n0068 {α : Type} [Fintype α] [DecidableEq α] (n r : ℕ) (X : Fin n → α) (g : (Fin r → α) → ℝ) : ℝ := (
  ((Finset.univ.filter (fun t : Fin r → Fin n => t.Injective)).sum (fun t => g (X ∘ t))) / ((Nat.descFactorial n r : ℕ) : ℝ)
)

noncomputable def hf_n0076 (Ω : Type*) [MeasurableSpace Ω] (n r : Nat) (X : Fin n → Ω) (g : (Fin r → Ω) → ℝ) : ℝ := (
  (n : ℝ)⁻¹ ^ r * ∑ i : Fin r → Fin n, g (fun j => X (i j))
)

theorem hf_edge_df75e9a0aaa0e0dfaa67 : (∀ {Ω : Type*} [MeasurableSpace Ω] (N n : ℕ) (X : Fin N → Ω) (g : (Fin n → Ω) → ℝ), hf_n0076 Ω N n X g = (N : ℝ)⁻¹ ^ n * ∑ x : Fin n → Fin N, g (fun i => X (x i))) := by
  intro Ω inst N n X g
  simp [hf_n0076]

end Source_024

namespace Source_025

theorem hf_edge_81d34cb57907d0becadc : (∀ (Ω : Type*) [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P]
    (n : ℕ) (X : Fin n → Ω → ℝ) (μ t h : ℝ)
    (h_indep : ProbabilityTheory.iIndepFun X P)
    (h_meas : ∀ i, Measurable (X i))
    (h_integrable : ∀ i, MeasureTheory.Integrable (X i) P)
    (h_exp_integrable : ∀ i, MeasureTheory.Integrable (fun ω => Real.exp (h * (X i ω - ∫ ω, X i ω ∂P))) P)
    (h_exp_sum_integrable : MeasureTheory.Integrable (fun ω => Real.exp (h * ((∑ i : Fin n, X i ω) - (∫ ω, ∑ i : Fin n, X i ω ∂P) - (n : ℝ) * t))) P), ∫ ω, Real.exp (h * ((∑ i : Fin n, X i ω) - (∫ ω, ∑ i : Fin n, X i ω ∂P) - (n : ℝ) * t)) ∂P =
      Real.exp (-h * (n : ℝ) * t) * ∏ i : Fin n, ∫ ω, Real.exp (h * (X i ω - ∫ ω, X i ω ∂P)) ∂P) := by
  intro Ω hΩ P hP n X μ t h h_indep h_meas h_integrable h_exp_integrable h_exp_sum_integrable
  classical
  let F : Ω → (i : Fin n) → ℝ := fun ω i => X i ω
  let g : (i : Fin n) → ℝ → ℝ := fun i x => Real.exp (h * (x - ∫ y, X i y ∂P))
  have hsum : (∫ ω, ∑ i : Fin n, X i ω ∂P) = ∑ i : Fin n, ∫ ω, X i ω ∂P := by
    apply MeasureTheory.integral_finsetSum
    intro i hi
    exact h_integrable i
  have hmap : MeasureTheory.Measure.map F P = MeasureTheory.Measure.pi (fun i => MeasureTheory.Measure.map (X i) P) := by
    simpa [F] using
      (ProbabilityTheory.iIndepFun.map_fun_eq_pi_map (fun i => (h_meas i).aemeasurable) h_indep)
  have hprod : (∫ ω, ∏ i : Fin n, g i (X i ω) ∂P) =
      ∏ i : Fin n, ∫ ω, g i (X i ω) ∂P := by
    let ν : Fin n → MeasureTheory.Measure ℝ := fun i => MeasureTheory.Measure.map (X i) P
    have hmeasF : Measurable F := Measurable.of_eval fun i => h_meas i
    have hmeasG : Measurable (fun z : (i : Fin n) → ℝ => ∏ i, g i (z i)) := by
      fun_prop
    have hmapInt : (∫ z : (i : Fin n) → ℝ, ∏ i, g i (z i) ∂MeasureTheory.Measure.map F P) =
        ∫ ω, ∏ i, g i (X i ω) ∂P := by
      exact MeasureTheory.integral_map hmeasF.aemeasurable hmeasG.aestronglyMeasurable
    have hleft : (∫ z : (i : Fin n) → ℝ, ∏ i, g i (z i) ∂MeasureTheory.Measure.pi ν) =
        ∏ i, ∫ x, g i x ∂ν i := by
      letI (i : Fin n) : MeasureTheory.SigmaFinite (ν i) := by
        dsimp [ν]
        infer_instance
      exact MeasureTheory.integral_fintype_prod_eq_prod (fun i x => g i x)
    have hfactor : (∏ i : Fin n, ∫ x, g i x ∂ν i) =
        ∏ i : Fin n, ∫ ω, g i (X i ω) ∂P := by
      apply Finset.prod_congr rfl
      intro i hi
      dsimp [ν]
      have hg : Measurable (g i) := by
        dsimp [g]
        fun_prop
      exact MeasureTheory.integral_map (μ := P) (h_meas i).aemeasurable hg.aestronglyMeasurable
    calc
      (∫ ω, ∏ i : Fin n, g i (X i ω) ∂P) =
          ∫ z : (i : Fin n) → ℝ, ∏ i, g i (z i) ∂MeasureTheory.Measure.map F P := hmapInt.symm
      _ = ∫ z : (i : Fin n) → ℝ, ∏ i, g i (z i) ∂MeasureTheory.Measure.pi ν := by
        rw [hmap]
      _ = ∏ i : Fin n, ∫ x, g i x ∂ν i := hleft
      _ = ∏ i : Fin n, ∫ ω, g i (X i ω) ∂P := hfactor
  have hexp (ω : Ω) :
      Real.exp (h * ((∑ i : Fin n, X i ω) - (∫ ω, ∑ i : Fin n, X i ω ∂P) - (n : ℝ) * t)) =
        Real.exp (-h * (n : ℝ) * t) * ∏ i : Fin n, g i (X i ω) := by
    rw [hsum]
    simp only [g]
    rw [← Real.exp_sum, ← Real.exp_add]
    congr 1
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib]
    simp only [← Finset.mul_sum]
    ring
  calc
    (∫ ω, Real.exp (h * ((∑ i : Fin n, X i ω) - (∫ ω, ∑ i : Fin n, X i ω ∂P) - (n : ℝ) * t)) ∂P) =
        ∫ ω, Real.exp (-h * (n : ℝ) * t) * ∏ i : Fin n, g i (X i ω) ∂P := by
          apply MeasureTheory.integral_congr_ae
          exact Filter.Eventually.of_forall hexp
    _ = Real.exp (-h * (n : ℝ) * t) * ∏ i : Fin n, ∫ ω, g i (X i ω) ∂P := by
          rw [MeasureTheory.integral_const_mul, hprod]
    _ = Real.exp (-h * (n : ℝ) * t) * ∏ i : Fin n, ∫ ω, Real.exp (h * (X i ω - ∫ ω, X i ω ∂P)) ∂P := by
          rfl

end Source_025

namespace Source_027

theorem hf_n0006 {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P] (n : ℕ) (hn : 0 < n) (S : Ω → ℝ) (hS_meas : Measurable S) (hS : MeasureTheory.Integrable S P) (ES t h μ : ℝ) (hES : ES = ∫ ω, S ω ∂P) (hμ : μ = ES / (n : ℝ)) (hpos : 0 < h) :
    P {ω | S ω / (n : ℝ) - μ ≥ t} = P {ω | S ω - ES ≥ (n : ℝ) * t} ∧
    P {ω | S ω - ES ≥ (n : ℝ) * t} ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (h * (S ω - ES - (n : ℝ) * t))) ∂P := by
  constructor
  · apply congrArg (fun A : Set Ω => P A)
    ext ω
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    change S ω / (n : ℝ) - μ ≥ t ↔ S ω - ES ≥ (n : ℝ) * t
    rw [hμ]
    have hdiv : S ω / (n : ℝ) - ES / (n : ℝ) = (S ω - ES) / (n : ℝ) := by ring
    rw [hdiv]
    constructor
    · intro hω
      have hm := (le_div_iff₀ hnR).mp (show t ≤ (S ω - ES) / (n : ℝ) from hω)
      nlinarith
    · intro hω
      apply (le_div_iff₀ hnR).mpr
      nlinarith
  · let A : Set Ω := {ω | S ω - ES ≥ (n : ℝ) * t}
    have hA : MeasurableSet A := by
      dsimp [A]
      exact measurableSet_Ici.preimage (hS_meas.sub measurable_const)
    have hpoint : ∀ ω, Set.indicator A (fun _ : Ω => (1 : ENNReal)) ω ≤
        ENNReal.ofReal (Real.exp (h * (S ω - ES - (n : ℝ) * t))) := by
      intro ω
      by_cases hω : ω ∈ A
      · have hnonneg : 0 ≤ h * (S ω - ES - (n : ℝ) * t) := by
          have hω' : (n : ℝ) * t ≤ S ω - ES := hω
          nlinarith [hpos]
        simp [Set.indicator_of_mem hω, Real.one_le_exp_iff.mpr hnonneg]
      · simp [Set.indicator, hω]
    calc
      P A = ∫⁻ ω, Set.indicator A (fun _ : Ω => (1 : ENNReal)) ω ∂P := by
        rw [MeasureTheory.lintegral_indicator hA]
        simp
      _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (h * (S ω - ES - (n : ℝ) * t))) ∂P :=
        MeasureTheory.lintegral_mono hpoint

end Source_027

namespace Source_028

theorem hf_n0007 {N : ℕ} (p x : Fin N → ℝ) (f : ℝ → ℝ)
    (hp : ∀ i, 0 < p i) (hsum : ∑ i, p i = 1)
    (hconv : ConvexOn ℝ Set.univ f) :
    f (∑ i, p i * x i) ≤ ∑ i, p i * f (x i) := by
  classical
  have hnonneg : ∀ i ∈ Finset.univ, 0 ≤ p i := by
    intro i hi
    exact le_of_lt (hp i)
  simpa [smul_eq_mul] using
    hconv.map_sum_le hnonneg hsum (by
      intro i hi
      exact Set.mem_univ (x i))

end Source_028

namespace Source_030

theorem hf_n0015
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P] (n : ℕ) (hn : 0 < n)
    (X : Fin n → Ω → ℝ) (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : ProbabilityTheory.iIndepFun X P)
    (a b : Fin n → ℝ)
    (hX_bounds : ∀ i ω, a i ≤ X i ω ∧ X i ω ≤ b i)
    (t : ℝ) (ht : 0 < t) :
    P.real {ω | (∑ i, X i ω) / (n : ℝ) -
        (∑ i, ∫ ω, X i ω ∂P) / (n : ℝ) ≥ t} ≤
      Real.exp (-2 * (n : ℝ)^2 * t^2 /
        (∑ i, (b i - a i)^2)) := by
  classical
  let Y : Fin n → Ω → ℝ := fun i ω => X i ω - ∫ ω, X i ω ∂P
  let c : Fin n → NNReal := fun i => (‖b i - a i‖₊ / (2 : NNReal)) ^ 2
  have hY_indep : ProbabilityTheory.iIndepFun Y P := by
    have hcomp := hX_indep.comp (fun i x => x - ∫ ω, X i ω ∂P)
      (fun i => measurable_id.sub_const _)
    have heq : (fun i => (fun x : ℝ => x - ∫ ω, X i ω ∂P) ∘ X i) = Y := by
      funext i ω
      rfl
    rw [heq] at hcomp
    exact hcomp
  have hI : ∀ i : Fin n, MeasureTheory.Integrable (X i) P := by
    intro i
    apply MeasureTheory.Integrable.of_bound (hX_meas i).aestronglyMeasurable
      (max ‖a i‖ ‖b i‖)
    filter_upwards with ω
    apply abs_le.mpr
    constructor
    · have ha := (hX_bounds i ω).1
      have hna : -‖a i‖ ≤ a i := neg_abs_le _
      have hm : -max ‖a i‖ ‖b i‖ ≤ -‖a i‖ := neg_le_neg (le_max_left _ _)
      linarith
    · have hb := (hX_bounds i ω).2
      exact le_trans hb (le_trans (le_abs_self _) (le_max_right _ _))
  have hY_sub : ∀ i ∈ Finset.univ, ProbabilityTheory.HasSubgaussianMGF (Y i) (c i) P := by
    intro i hi
    have hb : ∀ᵐ ω ∂P, Y i ω ∈ Set.Icc (a i - ∫ ω, X i ω ∂P) (b i - ∫ ω, X i ω ∂P) := by
      filter_upwards with ω
      change a i - ∫ ω, X i ω ∂P ≤ X i ω - ∫ ω, X i ω ∂P ∧ _
      exact ⟨sub_le_sub_right (hX_bounds i ω).1 _, sub_le_sub_right (hX_bounds i ω).2 _⟩
    have hc : ∫ ω, Y i ω ∂P = 0 := by
      simp [Y, MeasureTheory.integral_sub (hI i) (MeasureTheory.integrable_const _)]
    have hm : AEMeasurable (Y i) P := ((hX_meas i).sub_const _).aemeasurable
    simpa [Y, c, NNReal.coe_div, NNReal.coe_ofNat] using
      (ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
        (μ := P) (X := Y i) (hm := hm) (hb := hb) (hc := hc))
  have htail := ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
    hY_indep hY_sub (s := Finset.univ) (ε := (n : ℝ) * t) (by positivity)
  have hcoeff : 2 * (∑ i : Fin n, (c i : ℝ)) =
      (∑ i : Fin n, (b i - a i) ^ 2) / 2 := by
    simp only [c, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat]
    rw [Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    change 2 * (‖b i - a i‖ / 2) ^ 2 = (b i - a i) ^ 2 / 2
    rw [Real.norm_eq_abs]
    nlinarith [sq_abs (b i - a i)]
  have hevent : {ω | (∑ i : Fin n, X i ω) / (n : ℝ) -
      (∑ i : Fin n, ∫ ω, X i ω ∂P) / (n : ℝ) ≥ t} =
      {ω | (n : ℝ) * t ≤ ∑ i : Fin n, Y i ω} := by
    ext ω
    simp only [Set.mem_setOf_eq, Y]
    rw [div_sub_div_same]
    constructor <;> intro h
    · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have hs : (∑ i : Fin n, (X i ω - ∫ ω, X i ω ∂P)) =
          (∑ i : Fin n, X i ω) - (∑ i : Fin n, ∫ ω, X i ω ∂P) := by
        rw [Finset.sum_sub_distrib]
      have h' := (le_div_iff₀ hn').mp h
      nlinarith [hs]
    · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have hs : (∑ i : Fin n, (X i ω - ∫ ω, X i ω ∂P)) =
          (∑ i : Fin n, X i ω) - (∑ i : Fin n, ∫ ω, X i ω ∂P) := by
        rw [Finset.sum_sub_distrib]
      apply (le_div_iff₀ hn').2
      nlinarith [hs]
  rw [hevent]
  have hprob : P.real {ω | (n : ℝ) * t ≤ ∑ i : Fin n, Y i ω} ≤
      Real.exp (-((n : ℝ) * t) ^ 2 / (2 * ∑ i : Fin n, (c i : ℝ))) := by
    simpa using htail
  calc
    P.real {ω | (n : ℝ) * t ≤ ∑ i : Fin n, Y i ω} ≤
        Real.exp (-((n : ℝ) * t) ^ 2 / (2 * ∑ i : Fin n, (c i : ℝ))) := hprob
    _ = Real.exp (-2 * (n : ℝ) ^ 2 * t ^ 2 /
        (∑ i : Fin n, (b i - a i) ^ 2)) := by
      rw [hcoeff]
      congr 1
      ring

end Source_030

namespace Source_031

theorem hf_n0041 (a b h x : ℝ) (hab : a < b) (hax : a ≤ x) (hxb : x ≤ b) :
    Real.exp (h * x) ≤ ((b - x) / (b - a)) * Real.exp (h * a) +
      ((x - a) / (b - a)) * Real.exp (h * b) := by
  have hden : b - a ≠ 0 := ne_of_gt (sub_pos.mpr hab)
  have hu : 0 ≤ (b - x) / (b - a) :=
    div_nonneg (sub_nonneg.mpr hxb) (le_of_lt (sub_pos.mpr hab))
  have hv : 0 ≤ (x - a) / (b - a) :=
    div_nonneg (sub_nonneg.mpr hax) (le_of_lt (sub_pos.mpr hab))
  have hsum : (b - x) / (b - a) + (x - a) / (b - a) = 1 := by
    field_simp
    ring
  have hpoint :
      (b - x) / (b - a) * (h * a) + (x - a) / (b - a) * (h * b) = h * x := by
    field_simp
    ring
  have hconv : ConvexOn ℝ Set.univ Real.exp := convexOn_exp
  have hineq :
      Real.exp (((b - x) / (b - a)) • (h * a) + ((x - a) / (b - a)) • (h * b)) ≤
        ((b - x) / (b - a)) • Real.exp (h * a) +
          ((x - a) / (b - a)) • Real.exp (h * b) := by
    exact hconv.2 (Set.mem_univ _) (Set.mem_univ _) hu hv hsum
  have harg :
      ((b - x) / (b - a)) • (h * a) + ((x - a) / (b - a)) • (h * b) = h * x := by
    simpa [smul_eq_mul] using hpoint
  calc
    Real.exp (h * x) =
        Real.exp (((b - x) / (b - a)) • (h * a) + ((x - a) / (b - a)) • (h * b)) := by rw [← harg]
    _ ≤ ((b - x) / (b - a)) • Real.exp (h * a) + ((x - a) / (b - a)) • Real.exp (h * b) := hineq
    _ = ((b - x) / (b - a)) * Real.exp (h * a) + ((x - a) / (b - a)) * Real.exp (h * b) := by simp [smul_eq_mul]

end Source_031

namespace Source_034

noncomputable def hf_n0050 (t μ : ℝ) : ℝ := (
  (μ + t) / t ^ 2 * Real.log ((μ + t) / μ) + (1 - μ - t) / t ^ 2 * Real.log ((1 - μ - t) / (1 - μ))
)

end Source_034

namespace Source_036

noncomputable def hf_n0061 (c u : ℝ) : ℝ := (
  Real.log ((1 / (1 + u) * Real.exp (-c * u)) + (u / (1 + u) * Real.exp c))
)

end Source_036

namespace Source_037

noncomputable def hf_n0068 {α : Type} [Fintype α] [DecidableEq α] (n r : ℕ) (X : Fin n → α) (g : (Fin r → α) → ℝ) : ℝ := (
  ((Finset.univ.filter (fun t : Fin r → Fin n => t.Injective)).sum (fun t => g (X ∘ t))) / ((Nat.descFactorial n r : ℕ) : ℝ)
)

end Source_037

namespace Source_038

noncomputable def hf_n0076 (Ω : Type*) [MeasurableSpace Ω] (n r : Nat) (X : Fin n → Ω) (g : (Fin r → Ω) → ℝ) : ℝ := (
  (n : ℝ)⁻¹ ^ r * ∑ i : Fin r → Fin n, g (fun j => X (i j))
)

end Source_038

namespace Source_039

theorem hf_n0089 {N n : ℕ} (hN : n ≤ N) (c : Fin N → ℝ) (g : (Fin n → ℝ) → ℝ) [MeasurableSpace (Fin n ↪ Fin N)] [MeasurableSingletonClass (Fin n ↪ Fin N)] :
    MeasureTheory.integral (((Fintype.card (Fin n ↪ Fin N) : ENNReal)⁻¹) • (MeasureTheory.Measure.count : MeasureTheory.Measure (Fin n ↪ Fin N))) (fun x : Fin n ↪ Fin N => g (fun i => c (x i))) =
      (∑ x : Fin n ↪ Fin N, g (fun i => c (x i))) / (Nat.descFactorial N n : ℝ) := by
  classical
  have hcard : Fintype.card (Fin n ↪ Fin N) = Nat.descFactorial N n := by
    simpa using (Fintype.card_embedding_eq (α := Fin n) (β := Fin N))
  rw [MeasureTheory.integral_smul_measure, MeasureTheory.integral_count]
  rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, hcard]
  simp [div_eq_mul_inv, mul_comm]

end Source_039

namespace Source_041

theorem hf_n0101 (N : Nat) (hN : 0 < N) (x : Fin N → Real) (hx : ∀ i, 0 ≤ x i) : ∏ i, x i ≤ (∑ i, x i / (N : Real)) ^ N := by
  have h := Real.geom_mean_le_arith_mean
    (s := (Finset.univ : Finset (Fin N)))
    (w := fun _ : Fin N => (1 : ℝ)) (z := x)
    (by intro i hi; norm_num)
    (by simp [Fintype.card_fin]; exact_mod_cast hN)
    (by intro i hi; exact hx i)
  have hpow : (∏ i : Fin N, x i) ^ ((N : ℝ)⁻¹) ≤ (∑ i : Fin N, x i) / (N : ℝ) := by
    simpa [Finset.prod_pow, Finset.sum_mul, Fintype.card_fin] using h
  have hnonneg : 0 ≤ ∏ i : Fin N, x i := Finset.prod_nonneg fun i hi => hx i
  have hexponent : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  have hp := Real.rpow_le_rpow
    (by positivity : 0 ≤ (∏ i : Fin N, x i) ^ ((N : ℝ)⁻¹)) hpow hexponent
  have hleft : ((∏ i : Fin N, x i) ^ ((N : ℝ)⁻¹)) ^ (N : ℝ) = ∏ i : Fin N, x i := by
    rw [← Real.rpow_mul hnonneg]
    simp [ne_of_gt (show (0 : ℝ) < N by exact_mod_cast hN)]
  calc
    ∏ i : Fin N, x i = ((∏ i : Fin N, x i) ^ ((N : ℝ)⁻¹)) ^ (N : ℝ) := hleft.symm
    _ ≤ ((∑ i : Fin N, x i) / (N : ℝ)) ^ (N : ℝ) := hp
    _ = (∑ i : Fin N, x i / (N : ℝ)) ^ N := by simp [Finset.sum_div, Real.rpow_natCast]

end Source_041

namespace Source_042

theorem hf_n0102
    (Ω : Type*) [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P]
    (n : ℕ) (X : Fin n → Ω → ℝ) (μ t h : ℝ)
    (h_indep : ProbabilityTheory.iIndepFun X P)
    (h_meas : ∀ i, Measurable (X i))
    (h_integrable : ∀ i, MeasureTheory.Integrable (X i) P)
    (h_exp_integrable : ∀ i, MeasureTheory.Integrable (fun ω => Real.exp (h * (X i ω - ∫ ω, X i ω ∂P))) P)
    (h_exp_sum_integrable : MeasureTheory.Integrable (fun ω => Real.exp (h * ((∑ i : Fin n, X i ω) - (∫ ω, ∑ i : Fin n, X i ω ∂P) - (n : ℝ) * t))) P) :
    ∫ ω, Real.exp (h * ((∑ i : Fin n, X i ω) - (∫ ω, ∑ i : Fin n, X i ω ∂P) - (n : ℝ) * t)) ∂P =
      Real.exp (-h * (n : ℝ) * t) * ∏ i : Fin n, ∫ ω, Real.exp (h * (X i ω - ∫ ω, X i ω ∂P)) ∂P := by
  exact Source_025.hf_edge_81d34cb57907d0becadc Ω P n X μ t h
    h_indep h_meas h_integrable h_exp_integrable h_exp_sum_integrable

end Source_042

namespace PaperExtension

def node_n0001_sampleSum
    {Outcome : Type*} {count : ℕ}
    (samples : Fin count → Outcome → ℝ)
    (outcome : Outcome) : ℝ :=
  ∑ index : Fin count, samples index outcome

noncomputable def node_n0001_sampleMean
    {Outcome : Type*} {count : ℕ}
    (samples : Fin count → Outcome → ℝ)
    (outcome : Outcome) : ℝ :=
  node_n0001_sampleSum samples outcome / count

end PaperExtension

namespace PaperProgress

theorem sampleMean_add
    {Outcome : Type*} {count : ℕ}
    (first second : Fin count → Outcome → ℝ) (outcome : Outcome) :
    PaperExtension.node_n0001_sampleMean
      (fun i ω => first i ω + second i ω) outcome =
    PaperExtension.node_n0001_sampleMean first outcome +
      PaperExtension.node_n0001_sampleMean second outcome := by
  simp [PaperExtension.node_n0001_sampleMean,
    PaperExtension.node_n0001_sampleSum, Finset.sum_add_distrib, add_div]

end PaperProgress

namespace PaperProgress

theorem bernoulli_mgf_le_exponential
    (mean tilt : ℝ) :
    1 - mean + mean * Real.exp tilt ≤
      Real.exp (mean * (Real.exp tilt - 1)) := by
  have hexp := Real.add_one_le_exp (mean * (Real.exp tilt - 1))
  nlinarith

end PaperProgress

namespace PaperProgress

theorem bernoulli_product_mgf_bound
    {n : ℕ} (means : Fin n → ℝ) (tilt : ℝ)
    (hmean : ∀ i, 0 ≤ means i ∧ means i ≤ 1) :
    (∏ i : Fin n, (1 - means i + means i * Real.exp tilt)) ≤
      Real.exp ((Real.exp tilt - 1) * ∑ i : Fin n, means i) := by
  have hproduct :
      (∏ i : Fin n, (1 - means i + means i * Real.exp tilt)) ≤
        ∏ i : Fin n, Real.exp (means i * (Real.exp tilt - 1)) := by
    apply Finset.prod_le_prod₀
    · intro i hi
      have h : 0 ≤ means i * Real.exp tilt :=
        mul_nonneg (hmean i).1 (le_of_lt (Real.exp_pos _))
      linarith [(hmean i).2]
    · intro i hi
      exact bernoulli_mgf_le_exponential (means i) tilt
  calc
    (∏ i : Fin n, (1 - means i + means i * Real.exp tilt)) ≤
        ∏ i : Fin n, Real.exp (means i * (Real.exp tilt - 1)) := hproduct
    _ = Real.exp ((Real.exp tilt - 1) * ∑ i : Fin n, means i) := by
      rw [← Real.exp_sum]
      congr 1
      simp only [Finset.sum_mul, mul_comm]

end PaperProgress

namespace PaperProgress

theorem bounded_independent_sum_hoeffding
    {Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P]
    (n : ℕ) (X : Fin n → Ω → ℝ)
    (hindependent : ProbabilityTheory.iIndepFun X P)
    (hmeasurable : ∀ i, Measurable (X i))
    (hbounded : ∀ i ω, 0 ≤ X i ω ∧ X i ω ≤ 1)
    (deviation : ℝ) (hdeviation : 0 ≤ deviation) :
    P.real {ω | deviation ≤
      ∑ i : Fin n, (X i ω - ∫ η, X i η ∂P)} ≤
      Real.exp (-deviation ^ 2 /
        (2 * ∑ _i : Fin n, (((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : NNReal) : ℝ))) := by
  have hsub (i : Fin n) :
      ProbabilityTheory.HasSubgaussianMGF
        (fun ω => X i ω - ∫ η, X i η ∂P)
        ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2) P := by
    apply ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc
      (hmeasurable i).aemeasurable
    exact Filter.Eventually.of_forall (fun ω => hbounded i ω)
  have hcentered : ProbabilityTheory.iIndepFun
      (fun i ω => X i ω - ∫ η, X i η ∂P) P := by
    exact hindependent.comp
      (fun i (x : ℝ) => x - ∫ η, X i η ∂P)
      (by intro i; fun_prop)
  have htail :=
    ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
      (X := fun i ω => X i ω - ∫ η, X i η ∂P)
      (c := fun _ => ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2))
      (s := Finset.univ) hcentered
      (fun i _ => hsub i) hdeviation
  simpa using htail

end PaperProgress

namespace PaperProgress

theorem bounded_independent_sum_hoeffding_standard
    {Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P]
    (n : ℕ) (hn : 0 < n) (X : Fin n → Ω → ℝ)
    (hindependent : ProbabilityTheory.iIndepFun X P)
    (hmeasurable : ∀ i, Measurable (X i))
    (hbounded : ∀ i ω, 0 ≤ X i ω ∧ X i ω ≤ 1)
    (deviation : ℝ) (hdeviation : 0 ≤ deviation) :
    P.real {ω | deviation ≤
      ∑ i : Fin n, (X i ω - ∫ η, X i η ∂P)} ≤
      Real.exp (-2 * deviation ^ 2 / (n : ℝ)) := by
  have h := bounded_independent_sum_hoeffding
    P n X hindependent hmeasurable hbounded deviation hdeviation
  have hparameter :
      (∑ _i : Fin n, (((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : NNReal) : ℝ)) =
        (n : ℝ) / 4 := by
    simp [Fintype.card_fin]
    ring
  rw [hparameter] at h
  have hnreal : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  convert h using 1
  congr 1
  field_simp
  ring

end PaperProgress

namespace PaperProgress

theorem bounded_independent_sample_mean_tail
    {Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P]
    (n : ℕ) (hn : 0 < n) (X : Fin n → Ω → ℝ)
    (hindependent : ProbabilityTheory.iIndepFun X P)
    (hmeasurable : ∀ i, Measurable (X i))
    (hbounded : ∀ i ω, 0 ≤ X i ω ∧ X i ω ≤ 1)
    (deviation : ℝ) (hdeviation : 0 ≤ deviation) :
    P.real {ω | deviation ≤
      (∑ i : Fin n, X i ω) / (n : ℝ) -
        (∑ i : Fin n, ∫ η, X i η ∂P) / (n : ℝ)} ≤
      Real.exp (-2 * (n : ℝ) * deviation ^ 2) := by
  have hnreal : (0 : ℝ) < n := by exact_mod_cast hn
  have hset :
      {ω | deviation ≤
        (∑ i : Fin n, X i ω) / (n : ℝ) -
          (∑ i : Fin n, ∫ η, X i η ∂P) / (n : ℝ)} =
      {ω | (n : ℝ) * deviation ≤
        ∑ i : Fin n, (X i ω - ∫ η, X i η ∂P)} := by
    ext ω
    simp only [Set.mem_setOf_eq]
    rw [← sub_div, le_div_iff₀ hnreal, Finset.sum_sub_distrib]
    simpa only [mul_comm deviation (n : ℝ)]
  have h := bounded_independent_sum_hoeffding_standard
    P n hn X hindependent hmeasurable hbounded
    ((n : ℝ) * deviation)
    (mul_nonneg (le_of_lt hnreal) hdeviation)
  rw [← hset] at h
  have hexponent :
      -2 * ((n : ℝ) * deviation) ^ 2 / (n : ℝ) =
        -2 * (n : ℝ) * deviation ^ 2 := by
    field_simp
  rw [hexponent] at h
  exact h

end PaperProgress

namespace PaperProgress

theorem bounded_independent_sample_mean_around_expectation
    {Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P]
    (n : ℕ) (hn : 0 < n) (X : Fin n → Ω → ℝ)
    (hindependent : ProbabilityTheory.iIndepFun X P)
    (hmeasurable : ∀ i, Measurable (X i))
    (hbounded : ∀ i ω, 0 ≤ X i ω ∧ X i ω ≤ 1)
    (deviation : ℝ) (hdeviation : 0 ≤ deviation) :
    P.real {ω | deviation ≤
      (∑ i : Fin n, X i ω) / (n : ℝ) -
        ∫ η, (∑ i : Fin n, X i η) / (n : ℝ) ∂P} ≤
      Real.exp (-2 * (n : ℝ) * deviation ^ 2) := by
  have hI (i : Fin n) : MeasureTheory.Integrable (X i) P := by
    apply MeasureTheory.Integrable.of_mem_Icc 0 1
      (hmeasurable i).aemeasurable
    exact Filter.Eventually.of_forall (fun ω => hbounded i ω)
  have hintegral :
      (∫ η, (∑ i : Fin n, X i η) / (n : ℝ) ∂P) =
        (∑ i : Fin n, ∫ η, X i η ∂P) / (n : ℝ) := by
    rw [MeasureTheory.integral_div]
    congr 1
    exact MeasureTheory.integral_finsetSum Finset.univ
      (by intro i hi; exact hI i)
  rw [hintegral]
  exact bounded_independent_sample_mean_tail
    P n hn X hindependent hmeasurable hbounded deviation hdeviation

end PaperProgress

namespace PaperProgress

theorem bounded_independent_sum_lower_hoeffding_standard
    {Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P]
    (n : ℕ) (hn : 0 < n) (X : Fin n → Ω → ℝ)
    (hindependent : ProbabilityTheory.iIndepFun X P)
    (hmeasurable : ∀ i, Measurable (X i))
    (hbounded : ∀ i ω, 0 ≤ X i ω ∧ X i ω ≤ 1)
    (deviation : ℝ) (hdeviation : 0 ≤ deviation) :
    P.real {ω | (∑ i : Fin n, (X i ω - ∫ η, X i η ∂P)) ≤
      -deviation} ≤ Real.exp (-2 * deviation ^ 2 / (n : ℝ)) := by
  have hsub (i : Fin n) :
      ProbabilityTheory.HasSubgaussianMGF
        (fun ω => X i ω - ∫ η, X i η ∂P)
        ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2) P := by
    apply ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc
      (hmeasurable i).aemeasurable
    exact Filter.Eventually.of_forall (fun ω => hbounded i ω)
  have hcentered : ProbabilityTheory.iIndepFun
      (fun i ω => X i ω - ∫ η, X i η ∂P) P := by
    exact hindependent.comp
      (fun i (x : ℝ) => x - ∫ η, X i η ∂P)
      (by intro i; fun_prop)
  have hsum := ProbabilityTheory.HasSubgaussianMGF.sum_of_iIndepFun
    (X := fun i ω => X i ω - ∫ η, X i η ∂P)
    (c := fun _ => ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2))
    (s := Finset.univ) hcentered (fun i _ => hsub i)
  have htail := hsum.neg.measure_ge_le hdeviation
  have hparameter :
      (∑ _i : Fin n, (((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : NNReal) : ℝ)) =
        (n : ℝ) / 4 := by
    simp [Fintype.card_fin]
    ring
  have hnreal : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  convert htail using 1
  · congr 1
    ext ω
    simp only [Set.mem_setOf_eq, Pi.neg_apply]
    constructor <;> intro h <;> linarith
  · rw [NNReal.coe_sum, hparameter]
    field_simp
    ring

end PaperProgress

namespace PaperProgress

theorem bounded_independent_sum_two_sided_hoeffding
    {Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P]
    (n : ℕ) (hn : 0 < n) (X : Fin n → Ω → ℝ)
    (hindependent : ProbabilityTheory.iIndepFun X P)
    (hmeasurable : ∀ i, Measurable (X i))
    (hbounded : ∀ i ω, 0 ≤ X i ω ∧ X i ω ≤ 1)
    (deviation : ℝ) (hdeviation : 0 ≤ deviation) :
    P.real {ω | deviation ≤
      |∑ i : Fin n, (X i ω - ∫ η, X i η ∂P)|} ≤
      2 * Real.exp (-2 * deviation ^ 2 / (n : ℝ)) := by
  let centered : Ω → ℝ :=
    fun ω => ∑ i : Fin n, (X i ω - ∫ η, X i η ∂P)
  have hset : {ω | deviation ≤ |centered ω|} =
      {ω | deviation ≤ centered ω} ∪
        {ω | centered ω ≤ -deviation} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_union]
    by_cases h : 0 ≤ centered ω
    · rw [abs_of_nonneg h]
      constructor
      · intro hge
        exact Or.inl hge
      · intro hge
        rcases hge with hge | hle
        · exact hge
        · linarith
    · have hle : centered ω ≤ 0 := le_of_lt (lt_of_not_ge h)
      rw [abs_of_nonpos hle]
      constructor
      · intro hge
        exact Or.inr (by linarith)
      · intro hge
        rcases hge with hge | hge
        · linarith
        · linarith
  change P.real {ω | deviation ≤ |centered ω|} ≤ _
  rw [hset]
  calc
    P.real ({ω | deviation ≤ centered ω} ∪
      {ω | centered ω ≤ -deviation}) ≤
        P.real {ω | deviation ≤ centered ω} +
          P.real {ω | centered ω ≤ -deviation} :=
      MeasureTheory.measureReal_union_le _ _
    _ ≤ Real.exp (-2 * deviation ^ 2 / (n : ℝ)) +
          Real.exp (-2 * deviation ^ 2 / (n : ℝ)) := by
      apply add_le_add
      · exact bounded_independent_sum_hoeffding_standard
          P n hn X hindependent hmeasurable hbounded deviation hdeviation
      · exact bounded_independent_sum_lower_hoeffding_standard
          P n hn X hindependent hmeasurable hbounded deviation hdeviation
    _ = 2 * Real.exp (-2 * deviation ^ 2 / (n : ℝ)) := by ring

end PaperProgress

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Hoeffding

variable {Ω : Type*} [MeasurableSpace Ω]

def sumX {ι : Type*} [Fintype ι] (X : ι → Ω → ℝ) : Ω → ℝ := fun ω => ∑ i, X i ω

noncomputable def sampleMean {ι : Type*} [Fintype ι] (X : ι → Ω → ℝ) : Ω → ℝ :=
  fun ω => (∑ i, X i ω) / (Fintype.card ι : ℝ)

noncomputable def meanX {ι : Type*} [Fintype ι] (X : ι → Ω → ℝ) (μ : Measure Ω) : ℝ :=
  (∑ i, μ[X i]) / (Fintype.card ι : ℝ)

noncomputable def varX {ι : Type*} [Fintype ι] (X : ι → Ω → ℝ) (μ : Measure Ω) : ℝ :=
  variance (sumX X) μ / (Fintype.card ι : ℝ)

def tailEvent {ι : Type*} [Fintype ι] (X : ι → Ω → ℝ) (μ : Measure Ω) (t : ℝ) : Set Ω :=
  {ω | (Fintype.card ι : ℝ) * t ≤ sumX X ω - ∑ i, μ[X i]}

variable {ι : Type*} [Fintype ι] [Nonempty ι]

@[simp] lemma sumX_apply (X : ι → Ω → ℝ) (ω : Ω) : sumX X ω = ∑ i, X i ω := rfl

@[simp] lemma sampleMean_apply (X : ι → Ω → ℝ) (ω : Ω) :
    sampleMean X ω = (∑ i, X i ω) / (Fintype.card ι : ℝ) := rfl

@[simp] lemma tailEvent_apply (X : ι → Ω → ℝ) (μ : Measure Ω) (t : ℝ) (ω : Ω) :
    ω ∈ tailEvent X μ t ↔ (Fintype.card ι : ℝ) * t ≤ sumX X ω - ∑ i, μ[X i] := Iff.rfl

lemma sumX_sub_integral (X : ι → Ω → ℝ) (μ : Measure Ω) (ω : Ω) :
    sumX X ω - ∑ i, μ[X i] = ∑ i, (X i ω - μ[X i]) := by
  simp only [sumX_apply, Finset.sum_sub_distrib]

lemma card_pos : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos

lemma card_ne_zero : (Fintype.card ι : ℝ) ≠ 0 := ne_of_gt card_pos

lemma sum_integral_eq_card_mul_meanX (X : ι → Ω → ℝ) (μ : Measure Ω) :
    (∑ i, μ[X i]) = (Fintype.card ι : ℝ) * meanX X μ := by
  rw [meanX, mul_div_cancel₀ _ card_ne_zero]

lemma sampleMean_tailEvent (X : ι → Ω → ℝ) (μ : Measure Ω) (t : ℝ) :
    {ω | t ≤ sampleMean X ω - meanX X μ} = tailEvent X μ t := by
  ext ω
  simp only [Set.mem_ofPred_eq, tailEvent, sampleMean, meanX, sumX_apply]
  rw [show (∑ i, X i ω) / (Fintype.card ι : ℝ) - (∑ i, μ[X i]) / (Fintype.card ι : ℝ)
      = ((∑ i, X i ω) - ∑ i, μ[X i]) / (Fintype.card ι : ℝ) by ring]
  rw [le_div_iff₀ card_pos]
  constructor <;> intro h <;> linarith

lemma sampleMean_eq_mul_sumX (X : ι → Ω → ℝ) :
    sampleMean X = fun ω => ((Fintype.card ι : ℝ))⁻¹ * sumX X ω := by
  funext ω
  simp only [sampleMean_apply, sumX_apply, div_eq_inv_mul]

lemma variance_sampleMean (X : ι → Ω → ℝ) (μ : Measure Ω) :
    variance (sampleMean X) μ = varX X μ / (Fintype.card ι : ℝ) := by
  rw [sampleMean_eq_mul_sumX, variance_const_mul, varX]
  field_simp

lemma integral_sampleMean [IsProbabilityMeasure μ] (X : ι → Ω → ℝ)
    (hint : ∀ i, Integrable (X i) μ) :
    μ[sampleMean X] = meanX X μ := by
  have h : μ[sampleMean X] = ((Fintype.card ι : ℝ))⁻¹ * ∫ a, sumX X a ∂μ := by
    rw [sampleMean_eq_mul_sumX, integral_const_mul]
  rw [h, meanX, div_eq_inv_mul]
  congr 1
  simp only [sumX_apply]
  rw [integral_finsetSum]
  intro i _
  exact hint i

theorem bienayme_chebyshev [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : MemLp Y 2 μ)
    {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ |Y ω - μ[Y]|} ≤ variance Y μ / t ^ 2 := by
  have h := meas_ge_le_variance_div_sq (μ := μ) (X := Y) hY (c := t) ht
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal
    (div_nonneg (variance_nonneg Y μ) (sq_nonneg t)) h

theorem cantelli [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : MemLp Y 2 μ)
    {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ Y ω - μ[Y]} ≤ variance Y μ / (variance Y μ + t ^ 2) := by
  set v := variance Y μ with hv
  set c := μ[Y] with hc
  have hYint : Integrable Y μ := hY.integrable (by norm_num)
  have hY2 : Integrable (fun ω => (Y ω - c) ^ 2) μ := by
    have heq : (fun ω => (Y ω - c) ^ 2) = fun ω => Y ω ^ 2 - (2 * c) * Y ω + c ^ 2 := by
      funext ω; ring
    rw [heq]
    exact (hY.integrable_sq.sub (hYint.const_mul (2 * c))).add
      (integrable_const (c ^ 2))
  rcases eq_or_lt_of_le (variance_nonneg Y μ) with hv0 | hvpos
  · 
    have hsq : ∫ ω, (Y ω - c) ^ 2 ∂μ = 0 := by
      rw [← variance_eq_integral hY.aestronglyMeasurable.aemeasurable, hv0]
    have hz : (fun ω => (Y ω - c) ^ 2) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) hY2).mp hsq
    have hae : Y =ᵐ[μ] fun _ => c := by
      filter_upwards [hz] with ω hω
      have h1 : (Y ω - c) ^ 2 = 0 := hω
      have h2 : Y ω - c = 0 := by nlinarith [sq_nonneg (Y ω - c)]
      linarith
    have hzero : μ.real {ω | t ≤ Y ω - c} = 0 := by
      rw [measureReal_def]
      have hmeas : μ {ω | t ≤ Y ω - c} = 0 := by
        apply measure_mono_null _ (ae_iff.mp hae)
        intro ω hω
        simp only [Set.mem_ofPred_eq] at hω
        intro hEq
        rw [hEq] at hω
        linarith
      rw [hmeas]; simp
    rw [hzero]
    have hvz : v = 0 := hv0.symm
    rw [hvz]
    simp
  · set s := v / t with hs
    have hs0 : 0 < s := div_pos hvpos ht
    have hsub : {ω | t ≤ Y ω - c} ⊆ {ω | (t + s) ^ 2 ≤ (Y ω - c + s) ^ 2} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      have h1 : 0 < Y ω - c + s := by linarith
      nlinarith [hω, hs0]
    have hZnn : 0 ≤ᵐ[μ] fun ω => (Y ω - c + s) ^ 2 :=
      ae_of_all _ (fun ω => sq_nonneg _)
    have hmean0 : ∫ ω, (Y ω - c) ∂μ = 0 := by
      rw [integral_sub hYint (integrable_const c), hc, integral_const]
      simp
    have hvar : ∫ ω, (Y ω - c) ^ 2 ∂μ = v := by
      rw [hv]
      exact (variance_eq_integral hY.aestronglyMeasurable.aemeasurable).symm
    have hZint : Integrable (fun ω => (Y ω - c + s) ^ 2) μ := by
      have heq : (fun ω => (Y ω - c + s) ^ 2)
          = fun ω => (Y ω - c) ^ 2 + (2 * s) * (Y ω - c) + s ^ 2 := by
        funext ω; ring
      rw [heq]
      exact (hY2.add ((hYint.sub (integrable_const c)).const_mul (2 * s))).add
        (integrable_const (s ^ 2))
    have hZval : ∫ ω, (Y ω - c + s) ^ 2 ∂μ = v + s ^ 2 := by
      have hfun : (fun ω => (Y ω - c + s) ^ 2)
          = fun ω => (Y ω - c) ^ 2 + (2 * s) * (Y ω - c) + s ^ 2 := by
        funext ω; ring
      calc ∫ ω, (Y ω - c + s) ^ 2 ∂μ
          = ∫ ω, ((Y ω - c) ^ 2 + (2 * s) * (Y ω - c) + s ^ 2) ∂μ := by rw [hfun]
        _ = ∫ ω, ((Y ω - c) ^ 2 + (2 * s) * (Y ω - c)) ∂μ + ∫ ω, s ^ 2 ∂μ := by
              rw [integral_add]
              · exact (hY2.add ((hYint.sub (integrable_const c)).const_mul (2 * s)))
              · exact integrable_const (s ^ 2)
        _ = (∫ ω, (Y ω - c) ^ 2 ∂μ + ∫ ω, (2 * s) * (Y ω - c) ∂μ) + ∫ ω, s ^ 2 ∂μ := by
              rw [integral_add]
              · exact hY2
              · exact (hYint.sub (integrable_const c)).const_mul (2 * s)
        _ = v + s ^ 2 := by
              rw [integral_const_mul, hmean0, hvar, integral_const]
              simp
    have hmkv := mul_meas_ge_le_integral_of_nonneg hZnn hZint ((t + s) ^ 2)
    have hpr : μ.real {ω | t ≤ Y ω - c} ≤
        μ.real {ω | (t + s) ^ 2 ≤ (Y ω - c + s) ^ 2} :=
      measureReal_mono hsub (measure_ne_top _ _)
    have hpos : 0 < (t + s) ^ 2 := by positivity
    have hstep : μ.real {ω | (t + s) ^ 2 ≤ (Y ω - c + s) ^ 2} ≤
        (∫ ω, (Y ω - c + s) ^ 2 ∂μ) / (t + s) ^ 2 := by
      rw [le_div_iff₀ hpos]
      calc μ.real {ω | (t + s) ^ 2 ≤ (Y ω - c + s) ^ 2} * (t + s) ^ 2
          = (t + s) ^ 2 * μ.real {ω | (t + s) ^ 2 ≤ (Y ω - c + s) ^ 2} := by ring
        _ ≤ ∫ ω, (Y ω - c + s) ^ 2 ∂μ := hmkv
    have halg : (v + (v / t) ^ 2) / (t + v / t) ^ 2 = v / (v + t ^ 2) := by
      have h2 : v + t ^ 2 ≠ 0 := by positivity
      have h3 : (t + v / t) ^ 2 ≠ 0 := by positivity
      rw [div_eq_div_iff h3 h2]
      field_simp
      ring
    calc μ.real {ω | t ≤ Y ω - c}
        ≤ (∫ ω, (Y ω - c + s) ^ 2 ∂μ) / (t + s) ^ 2 := hpr.trans hstep
      _ = v / (v + t ^ 2) := by rw [hZval, hs, halg]

theorem bienayme_chebyshev_sampleMean [IsProbabilityMeasure μ] (X : ι → Ω → ℝ)
    (hY : MemLp (sampleMean X) 2 μ) (hint : ∀ i, Integrable (X i) μ) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ |sampleMean X ω - meanX X μ|} ≤
      varX X μ / ((Fintype.card ι : ℝ) * t ^ 2) := by
  have h := bienayme_chebyshev (μ := μ) hY ht
  rw [integral_sampleMean X hint, variance_sampleMean] at h
  calc μ.real {ω | t ≤ |sampleMean X ω - meanX X μ|}
      ≤ varX X μ / (Fintype.card ι : ℝ) / t ^ 2 := h
    _ = varX X μ / ((Fintype.card ι : ℝ) * t ^ 2) := by rw [div_div]

theorem chebyshev_one_sided_sampleMean [IsProbabilityMeasure μ] (X : ι → Ω → ℝ)
    (hY : MemLp (sampleMean X) 2 μ) (hint : ∀ i, Integrable (X i) μ) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ sampleMean X ω - meanX X μ} ≤
      varX X μ / (varX X μ + (Fintype.card ι : ℝ) * t ^ 2) := by
  have h := cantelli (μ := μ) hY ht
  rw [integral_sampleMean X hint, variance_sampleMean] at h
  calc μ.real {ω | t ≤ sampleMean X ω - meanX X μ}
      ≤ varX X μ / (Fintype.card ι : ℝ) /
          (varX X μ / (Fintype.card ι : ℝ) + t ^ 2) := h
    _ = varX X μ / (varX X μ + (Fintype.card ι : ℝ) * t ^ 2) := by
        have hvar : 0 ≤ varX X μ := by
          rw [varX]
          exact div_nonneg (variance_nonneg _ _) (le_of_lt card_pos)
        have h1 : 0 ≤ varX X μ / (Fintype.card ι : ℝ) := div_nonneg hvar (le_of_lt card_pos)
        have hd1 : varX X μ / (Fintype.card ι : ℝ) + t ^ 2 ≠ 0 := by positivity
        have hd2 : varX X μ + (Fintype.card ι : ℝ) * t ^ 2 ≠ 0 := by positivity
        rw [div_eq_div_iff hd1 hd2]
        field_simp

end Hoeffding

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Hoeffding

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {m0 : MeasurableSpace Ω} {μ : Measure Ω}

theorem doob_maximal_ineq [IsFiniteMeasure μ] {f : ℕ → Ω → ℝ} {𝒢 : Filtration ℕ m0}
    (hsub : Submartingale f 𝒢 μ) (hnonneg : 0 ≤ f) {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    μ.real {ω | ε ≤ (Finset.range (n + 1)).sup'
        ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩ (fun k => f k ω)}
      ≤ (∫ ω, f n ω ∂μ) / ε := by
  set H : (Finset.range (n + 1)).Nonempty :=
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩ with hH
  have h := maximal_ineq hsub hnonneg (ε := ε.toNNReal) n
  have hInt : Integrable (f n) μ := hsub.integrable n
  
  have hset : {ω | ((ε.toNNReal : ℝ≥0) : ℝ) ≤ (Finset.range (n + 1)).sup' H (fun k => f k ω)}
      = {ω | ε ≤ (Finset.range (n + 1)).sup' H (fun k => f k ω)} := by
    ext ω
    rw [Real.coe_toNNReal ε hε.le]
  have h2 : (ε : ℝ) * (μ {ω | ε ≤ (Finset.range (n + 1)).sup' H (fun k => f k ω)}).toReal
      ≤ ∫ ω in {ω | ε ≤ (Finset.range (n + 1)).sup' H (fun k => f k ω)}, f n ω ∂μ := by
    have hh := h
    rw [hset] at hh
    have hm := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
    rw [ENNReal.toReal_mul] at hm
    have hcoe : (((ε.toNNReal : ℝ≥0)) : ℝ≥0∞).toReal = ε := by
      rw [ENNReal.coe_toReal]
      exact Real.coe_toNNReal ε hε.le
    rw [hcoe, ENNReal.toReal_ofReal (integral_nonneg fun ω => hnonneg n ω)] at hm
    simpa using hm
  have h3 : ∫ ω in {ω | ε ≤ (Finset.range (n + 1)).sup' H (fun k => f k ω)}, f n ω ∂μ
      ≤ ∫ ω, f n ω ∂μ :=
    setIntegral_le_integral hInt (Filter.Eventually.of_forall fun ω => hnonneg n ω)
  have h4 : (μ {ω | ε ≤ (Finset.range (n + 1)).sup' H (fun k => f k ω)}).toReal
      ≤ (∫ ω, f n ω ∂μ) / ε := by
    rw [le_div_iff₀ hε]
    linarith
  simpa [Measure.real, hH] using h4

theorem hoeffding_217 [IsFiniteMeasure μ] {S : ℕ → Ω → ℝ} {mS : ℕ → ℝ}
    {𝒢 : Filtration ℕ m0} {h t : ℝ} (hh : 0 < h)
    (hsub : Submartingale (fun m ω => Real.exp (h * (S m ω - mS m))) 𝒢 μ) (n : ℕ) :
    μ.real {ω | t ≤ (Finset.range (n + 1)).sup'
        ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩ (fun m => S m ω - mS m)}
      ≤ ∫ ω, Real.exp (h * (S n ω - mS n) - h * t) ∂μ := by
  set H : (Finset.range (n + 1)).Nonempty :=
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩ with hH
  have hε : 0 < Real.exp (h * t) := Real.exp_pos _
  have hnonneg : 0 ≤ (fun m ω => Real.exp (h * (S m ω - mS m))) := by
    intro m ω
    exact (Real.exp_pos _).le
  have hdoob := doob_maximal_ineq hsub hnonneg hε n
  
  have hsub_set : {ω | t ≤ (Finset.range (n + 1)).sup' H (fun m => S m ω - mS m)}
      ⊆ {ω | Real.exp (h * t) ≤ (Finset.range (n + 1)).sup' H
          (fun m => Real.exp (h * (S m ω - mS m)))} := by
    intro ω hω
    obtain ⟨k, hk, hksup⟩ := Finset.exists_mem_eq_sup' H (fun m => S m ω - mS m)
    have hle : t ≤ S k ω - mS k := by
      rw [← hksup]
      exact hω
    have h1 : Real.exp (h * t) ≤ Real.exp (h * (S k ω - mS k)) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    have h2 : Real.exp (h * (S k ω - mS k))
        ≤ (Finset.range (n + 1)).sup' H (fun m => Real.exp (h * (S m ω - mS m))) :=
      Finset.le_sup' (fun m => Real.exp (h * (S m ω - mS m))) hk
    exact le_trans h1 h2
  have hmono : μ.real {ω | t ≤ (Finset.range (n + 1)).sup' H (fun m => S m ω - mS m)}
      ≤ μ.real {ω | Real.exp (h * t) ≤ (Finset.range (n + 1)).sup' H
          (fun m => Real.exp (h * (S m ω - mS m)))} :=
    ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub_set)
  calc μ.real {ω | t ≤ (Finset.range (n + 1)).sup' H (fun m => S m ω - mS m)}
      ≤ μ.real {ω | Real.exp (h * t) ≤ (Finset.range (n + 1)).sup' H
          (fun m => Real.exp (h * (S m ω - mS m)))} := hmono
    _ ≤ (∫ ω, Real.exp (h * (S n ω - mS n)) ∂μ) / Real.exp (h * t) := hdoob
    _ = ∫ ω, Real.exp (h * (S n ω - mS n) - h * t) ∂μ := by
        rw [← integral_div]
        congr 1
        ext ω
        rw [Real.exp_sub]

end

end Hoeffding

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Hoeffding

variable {Ω : Type*} [MeasurableSpace Ω]

theorem exp_line_le {a b x h : ℝ} (hab : a < b) (hx : x ∈ Set.Icc a b) :
    Real.exp (h * x) ≤
      ((b - x) / (b - a)) * Real.exp (h * a) + ((x - a) / (b - a)) * Real.exp (h * b) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  set t := (b - x) / (b - a) with ht
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.2) (le_of_lt hba)
  have ht1 : 0 ≤ 1 - t := by
    have h : t ≤ 1 := by
      rw [ht, div_le_one hba]; linarith [hx.1]
    linarith
  have hsum : t + (1 - t) = 1 := by ring
  have hba' : b - a ≠ 0 := ne_of_gt hba
  have hconv : Real.exp (t • (h * a) + (1 - t) • (h * b)) ≤
      t • Real.exp (h * a) + (1 - t) • Real.exp (h * b) :=
    convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ht0 ht1 hsum
  have harg : t • (h * a) + (1 - t) • (h * b) = h * x := by
    rw [ht]
    simp only [smul_eq_mul]
    field_simp
    ring
  have ht' : 1 - t = (x - a) / (b - a) := by
    rw [ht]; field_simp; ring
  rw [harg] at hconv
  simpa [smul_eq_mul, ht'] using hconv

theorem lemma1 [IsProbabilityMeasure μ] {X : Ω → ℝ} {a b h : ℝ}
    (hm : AEMeasurable X μ) (hb : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc a b) (hab : a < b) :
    mgf X μ h ≤ ((b - μ[X]) / (b - a)) * Real.exp (h * a) +
      ((μ[X] - a) / (b - a)) * Real.exp (h * b) := by
  have hX : Integrable X μ := Integrable.of_mem_Icc a b hm hb
  have hexp : Integrable (fun ω => Real.exp (h * X ω)) μ :=
    integrable_exp_mul_of_mem_Icc hm hb
  have hba : b - a ≠ 0 := ne_of_gt (sub_pos.mpr hab)
  
  have hline : Integrable (fun ω =>
      ((b - X ω) / (b - a)) * Real.exp (h * a) +
      ((X ω - a) / (b - a)) * Real.exp (h * b)) μ := by
    have h1 : Integrable (fun ω => ((b - X ω) / (b - a)) * Real.exp (h * a)) μ := by
      have : Integrable (fun ω => (b - X ω) / (b - a)) μ := by
        have h' : Integrable (fun ω => (b - a)⁻¹ * (b - X ω)) μ :=
          ((integrable_const b).sub hX).const_mul (b - a)⁻¹
        simpa [div_eq_inv_mul] using h'
      exact this.mul_const _
    have h2 : Integrable (fun ω => ((X ω - a) / (b - a)) * Real.exp (h * b)) μ := by
      have : Integrable (fun ω => (X ω - a) / (b - a)) μ := by
        have h' : Integrable (fun ω => (b - a)⁻¹ * (X ω - a)) μ :=
          (hX.sub (integrable_const a)).const_mul (b - a)⁻¹
        simpa [div_eq_inv_mul] using h'
      exact this.mul_const _
    exact h1.add h2
  
  have hpoint : (fun ω => Real.exp (h * X ω)) ≤ᵐ[μ] fun ω =>
      ((b - X ω) / (b - a)) * Real.exp (h * a) +
      ((X ω - a) / (b - a)) * Real.exp (h * b) := by
    filter_upwards [hb] with ω hω
    exact exp_line_le hab hω
  have hmono := integral_mono_ae hexp hline hpoint
  
  have hbX : ∫ ω, (b - X ω) ∂μ = b - μ[X] := by
    rw [integral_sub (integrable_const b) hX, integral_const]
    simp
  have hXa : ∫ ω, (X ω - a) ∂μ = μ[X] - a := by
    rw [integral_sub hX (integrable_const a), integral_const]
    simp
  have hint : ∫ ω, ((b - X ω) / (b - a)) * Real.exp (h * a) +
      ((X ω - a) / (b - a)) * Real.exp (h * b) ∂μ
      = ((b - μ[X]) / (b - a)) * Real.exp (h * a) +
        ((μ[X] - a) / (b - a)) * Real.exp (h * b) := by
    have h1 : ∫ ω, ((b - X ω) / (b - a)) * Real.exp (h * a) ∂μ
        = ((b - μ[X]) / (b - a)) * Real.exp (h * a) := by
      rw [integral_mul_const, integral_div, hbX]
    have h2 : ∫ ω, ((X ω - a) / (b - a)) * Real.exp (h * b) ∂μ
        = ((μ[X] - a) / (b - a)) * Real.exp (h * b) := by
      rw [integral_mul_const, integral_div, hXa]
    rw [integral_add]
    · rw [h1, h2]
    · 
      have : Integrable (fun ω => (b - X ω) / (b - a)) μ := by
        have h' : Integrable (fun ω => (b - a)⁻¹ * (b - X ω)) μ :=
          ((integrable_const b).sub hX).const_mul (b - a)⁻¹
        simpa [div_eq_inv_mul] using h'
      exact this.mul_const _
    · have : Integrable (fun ω => (X ω - a) / (b - a)) μ := by
        have h' : Integrable (fun ω => (b - a)⁻¹ * (X ω - a)) μ :=
          (hX.sub (integrable_const a)).const_mul (b - a)⁻¹
        simpa [div_eq_inv_mul] using h'
      exact this.mul_const _
  rw [← hint]
  exact hmono

theorem jensen_convex {ι : Type*} {s : Finset ι} {f : ℝ → ℝ} {I : Set ℝ}
    (hf : ConvexOn ℝ I f) {p x : ι → ℝ}
    (hp : ∀ i ∈ s, 0 ≤ p i) (hp1 : ∑ i ∈ s, p i = 1) (hx : ∀ i ∈ s, x i ∈ I) :
    f (∑ i ∈ s, p i * x i) ≤ ∑ i ∈ s, p i * f (x i) := by
  have h := hf.map_sum_le hp hp1 hx
  simpa [smul_eq_mul] using h

theorem exp_jensen {ι : Type*} {s : Finset ι} {p x : ι → ℝ}
    (hp : ∀ i ∈ s, 0 ≤ p i) (hp1 : ∑ i ∈ s, p i = 1) :
    Real.exp (∑ i ∈ s, p i * x i) ≤ ∑ i ∈ s, p i * Real.exp (x i) :=
  jensen_convex convexOn_exp hp hp1 (fun _ _ => Set.mem_univ _)

theorem rpow_le_affine {y t : ℝ} (hy : 0 ≤ y) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    y ^ t ≤ (1 - t) + t * y := by
  have h := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1 - t) (w₂ := t)
    (p₁ := 1) (p₂ := y) (by linarith) ht0 (by norm_num) hy (by ring)
  simpa using h

end Hoeffding

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Hoeffding

variable {Ω : Type*} [MeasurableSpace Ω]
variable {ι : Type*} [Fintype ι] [Nonempty ι]
variable {μ : Measure Ω}

theorem chernoff_bound [IsProbabilityMeasure μ] (X : ι → Ω → ℝ) {t h : ℝ}
    (hh : 0 < h)
    (hint : Integrable (fun ω => Real.exp (h * (sumX X ω - ∑ i, μ[X i]))) μ) :
    μ.real (tailEvent X μ t) ≤
      Real.exp (-h * ((Fintype.card ι : ℝ) * t)) *
        mgf (fun ω => sumX X ω - ∑ i, μ[X i]) μ h := by
  have h := measure_ge_le_exp_mul_mgf (μ := μ)
    (X := fun ω => sumX X ω - ∑ i, μ[X i]) (t := h)
    ((Fintype.card ι : ℝ) * t) hh.le hint
  simpa [tailEvent, mgf] using h

theorem mgf_sum_centered [IsProbabilityMeasure μ] {X : ι → Ω → ℝ}
    (h_indep : iIndepFun X μ) (hX : ∀ i, AEMeasurable (X i) μ) (h : ℝ) :
    mgf (fun ω => sumX X ω - ∑ i, μ[X i]) μ h =
      ∏ i, mgf (fun ω => X i ω - μ[X i]) μ h := by
  have hY : iIndepFun (fun i ω => X i ω - μ[X i]) μ := by
    have h' := h_indep.comp (fun i (y : ℝ) => y - μ[X i]) (fun i => measurable_id.sub_const _)
    convert h' using 2 with i ω
    rfl
  have h := hY.mgf_sum₀ (t := h) (fun i => (hX i).sub_const _) Finset.univ
  have hF : (fun ω => sumX X ω - ∑ i, μ[X i]) = ∑ i, fun ω => X i ω - μ[X i] := by
    funext ω
    simp only [sumX_apply, Finset.sum_apply, Finset.sum_sub_distrib]
  rw [hF, h]

theorem mgf_le_unit_interval [IsProbabilityMeasure μ] {X : Ω → ℝ} {h : ℝ}
    (hm : AEMeasurable X μ) (hb : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc 0 1) :
    mgf X μ h ≤ (1 - μ[X]) + μ[X] * Real.exp h := by
  have h := lemma1 (μ := μ) (X := X) (a := 0) (b := 1) (h := h) hm hb zero_lt_one
  simpa [mul_comm, mul_left_comm, mul_assoc] using h

theorem prod_le_pow_mean {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) :
    ∏ i, a i ≤ ((∑ i, a i) / (Fintype.card ι : ℝ)) ^ Fintype.card ι := by
  set N : ℕ := Fintype.card ι with hN
  have hNpos : 0 < N := Fintype.card_pos
  have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hNr0 : (N : ℝ) ≠ 0 := ne_of_gt hNr
  
  have hgm : ∏ i, a i ^ ((N : ℝ))⁻¹ ≤ ∑ i, ((N : ℝ))⁻¹ * a i := by
    have h := Real.geom_mean_le_arith_mean_weighted (s := Finset.univ)
      (w := fun _ : ι => ((N : ℝ))⁻¹) (z := a)
      (fun i _ => by positivity)
      (by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hN]
        exact mul_inv_cancel₀ hNr0)
      (fun i _ => ha i)
    simpa using h
  have hrhs : ∑ i, ((N : ℝ))⁻¹ * a i = (∑ i, a i) / (N : ℝ) := by
    rw [← Finset.mul_sum, div_eq_mul_inv, mul_comm]
  rw [hrhs] at hgm
  have hnn : 0 ≤ ∏ i, a i ^ ((N : ℝ))⁻¹ :=
    Finset.prod_nonneg (fun i _ => Real.rpow_nonneg (ha i) _)
  have hpow := pow_le_pow_left₀ hnn hgm N
  
  have hlhs : (∏ i, a i ^ ((N : ℝ))⁻¹) ^ N = ∏ i, a i := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [← Real.rpow_natCast (a i ^ ((N : ℝ))⁻¹) N, ← Real.rpow_mul (ha i)]
    rw [inv_mul_cancel₀ hNr0, Real.rpow_one]
  rw [hlhs] at hpow
  simpa [hN] using hpow

end Hoeffding

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Hoeffding

variable {Ω : Type*} [MeasurableSpace Ω]
variable {ι : Type*} [Fintype ι] [Nonempty ι]
variable {μ : Measure Ω}

theorem hoeffding_subG {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ) {c : ι → ℝ≥0}
    (h_subG : ∀ i, HasSubgaussianMGF (X i) (c i) μ) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ ∑ i, X i ω} ≤ Real.exp (-ε ^ 2 / (2 * ∑ i, (c i : ℝ))) := by
  have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun (μ := μ) h_indep
    (s := Finset.univ) (c := c) (fun i _ => h_subG i) hε
  simpa using h

theorem hoeffding_weighted [IsProbabilityMeasure μ] {X : ι → Ω → ℝ}
    (h_indep : iIndepFun X μ) (hXm : ∀ i, AEMeasurable (X i) μ)
    {a b : ι → ℝ} (hab : ∀ i, a i < b i)
    (hb : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (a i) (b i))
    {lam : ι → ℝ} {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ ∑ i, lam i * (X i ω - μ[X i])} ≤
      Real.exp (-(2 * t ^ 2 / ∑ i, lam i ^ 2 * (b i - a i) ^ 2)) := by
  
  have hhalf : ∀ i, ((‖b i - a i‖₊ / 2) ^ 2 : ℝ≥0) =
      ⟨((b i - a i) / 2) ^ 2, by positivity⟩ := by
    intro i
    ext
    push_cast
    rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr (hab i))]
    rfl
  have hc : ∀ i, 0 ≤ lam i ^ 2 * (b i - a i) ^ 2 / 4 := fun i => by positivity
  
  have hsub : ∀ i, HasSubgaussianMGF (fun ω => lam i * (X i ω - μ[X i]))
      ⟨lam i ^ 2 * (b i - a i) ^ 2 / 4, hc i⟩ μ := by
    intro i
    have h0 : HasSubgaussianMGF (fun ω => X i ω - μ[X i])
        ((‖b i - a i‖₊ / 2) ^ 2) μ :=
      hasSubgaussianMGF_of_mem_Icc (X := X i) (a := a i) (b := b i) (hXm i) (hb i)
    rw [hhalf i] at h0
    have h1 := h0.const_mul (lam i)
    have h2 : ((⟨lam i ^ 2, sq_nonneg (lam i)⟩ : ℝ≥0) *
          (⟨((b i - a i) / 2) ^ 2, by positivity⟩ : ℝ≥0))
        = ⟨lam i ^ 2 * (b i - a i) ^ 2 / 4, hc i⟩ := by
      ext
      push_cast
      ring
    rw [← h2]
    exact h1
  
  have h_indep' : iIndepFun (fun i ω => lam i * (X i ω - μ[X i])) μ := by
    have h' := h_indep.comp (fun i (y : ℝ) => lam i * (y - μ[X i]))
      (fun i => measurable_const.mul (measurable_id.sub measurable_const))
    exact h'
  have h := hoeffding_subG (μ := μ) h_indep'
    (c := fun i => ⟨lam i ^ 2 * (b i - a i) ^ 2 / 4, hc i⟩) hsub ht.le
  
  have hsum : (∑ i, ((⟨lam i ^ 2 * (b i - a i) ^ 2 / 4, hc i⟩ : ℝ≥0) : ℝ))
      = (∑ i, lam i ^ 2 * (b i - a i) ^ 2) / 4 := by
    simp only [← Finset.sum_div]
  have hexp : -(t ^ 2) / (2 * ∑ i, ((⟨lam i ^ 2 * (b i - a i) ^ 2 / 4, hc i⟩ : ℝ≥0) : ℝ))
      = -(2 * t ^ 2 / ∑ i, lam i ^ 2 * (b i - a i) ^ 2) := by
    rcases eq_or_ne (∑ i, lam i ^ 2 * (b i - a i) ^ 2) 0 with hT | hT
    · rw [hsum, hT]; simp
    · rw [hsum]; field_simp; ring
  calc μ.real {ω | t ≤ ∑ i, lam i * (X i ω - μ[X i])}
      ≤ Real.exp (-(t ^ 2) /
          (2 * ∑ i, ((⟨lam i ^ 2 * (b i - a i) ^ 2 / 4, hc i⟩ : ℝ≥0) : ℝ))) := h
    _ = Real.exp (-(2 * t ^ 2 / ∑ i, lam i ^ 2 * (b i - a i) ^ 2)) := by rw [hexp]

theorem theorem2 [IsProbabilityMeasure μ] {X : ι → Ω → ℝ}
    (h_indep : iIndepFun X μ) (hXm : ∀ i, AEMeasurable (X i) μ)
    {a b : ι → ℝ} (hab : ∀ i, a i < b i)
    (hb : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (a i) (b i))
    {t : ℝ} (ht : 0 < t) :
    μ.real (tailEvent X μ t) ≤
      Real.exp (-(2 * (Fintype.card ι : ℝ) ^ 2 * t ^ 2 / ∑ i, (b i - a i) ^ 2)) := by
  have ht' : 0 < (Fintype.card ι : ℝ) * t := mul_pos card_pos ht
  have h := hoeffding_weighted (μ := μ) (X := X) h_indep hXm hab hb
    (lam := fun _ => 1) ht'
  
  have hset : tailEvent X μ t
      = {ω | (Fintype.card ι : ℝ) * t ≤ ∑ i, (1 : ℝ) * (X i ω - μ[X i])} := by
    ext ω
    simp only [tailEvent, Set.mem_ofPred_eq, one_mul, sumX_apply, Finset.sum_sub_distrib]
  
  have hexp : -(2 * ((Fintype.card ι : ℝ) * t) ^ 2 / ∑ i, (1 : ℝ) ^ 2 * (b i - a i) ^ 2)
      = -(2 * (Fintype.card ι : ℝ) ^ 2 * t ^ 2 / ∑ i, (b i - a i) ^ 2) := by
    simp only [one_pow, one_mul]
    ring
  calc μ.real (tailEvent X μ t)
      = μ.real {ω | (Fintype.card ι : ℝ) * t ≤ ∑ i, (1 : ℝ) * (X i ω - μ[X i])} := by
        rw [hset]
    _ ≤ Real.exp (-(2 * ((Fintype.card ι : ℝ) * t) ^ 2 / ∑ i, (1 : ℝ) ^ 2 * (b i - a i) ^ 2)) := h
    _ = Real.exp (-(2 * (Fintype.card ι : ℝ) ^ 2 * t ^ 2 / ∑ i, (b i - a i) ^ 2)) := by
        rw [hexp]

theorem theorem2_sampleMean [IsProbabilityMeasure μ] {X : ι → Ω → ℝ}
    (h_indep : iIndepFun X μ) (hXm : ∀ i, AEMeasurable (X i) μ)
    {a b : ι → ℝ} (hab : ∀ i, a i < b i)
    (hb : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (a i) (b i))
    {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ sampleMean X ω - meanX X μ} ≤
      Real.exp (-(2 * (Fintype.card ι : ℝ) ^ 2 * t ^ 2 / ∑ i, (b i - a i) ^ 2)) := by
  rw [sampleMean_tailEvent]
  exact theorem2 h_indep hXm hab hb ht

lemma sum_inv_mul_sub_eq (W : ι → Ω → ℝ) (μ : Measure Ω) (ω : Ω) :
    ∑ i, ((Fintype.card ι : ℝ))⁻¹ * (W i ω - μ[W i]) = sampleMean W ω - meanX W μ := by
  simp only [sampleMean_apply, meanX]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, mul_sub, ← div_eq_inv_mul, ← div_eq_inv_mul]

theorem corollary2_7 [IsProbabilityMeasure μ]
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Nonempty ι₁] [Fintype ι₂] [Nonempty ι₂]
    {Y : ι₁ → Ω → ℝ} {Z : ι₂ → Ω → ℝ}
    (h_indep : iIndepFun (Sum.elim Y Z) μ)
    (hYm : ∀ i, AEMeasurable (Y i) μ) (hZm : ∀ j, AEMeasurable (Z j) μ)
    {a b : ℝ} (hab : a < b)
    (hbY : ∀ i, ∀ᵐ ω ∂μ, Y i ω ∈ Set.Icc a b)
    (hbZ : ∀ j, ∀ᵐ ω ∂μ, Z j ω ∈ Set.Icc a b)
    {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ sampleMean Y ω - sampleMean Z ω - (meanX Y μ - meanX Z μ)} ≤
      Real.exp (-(2 * t ^ 2 /
        (((Fintype.card ι₁ : ℝ)⁻¹ + (Fintype.card ι₂ : ℝ)⁻¹) * (b - a) ^ 2))) := by
  
  have hXm : ∀ k : ι₁ ⊕ ι₂, AEMeasurable (Sum.elim Y Z k) μ := by
    rintro (i | j)
    · simpa using hYm i
    · simpa using hZm j
  have hb : ∀ k : ι₁ ⊕ ι₂, ∀ᵐ ω ∂μ, Sum.elim Y Z k ω ∈ Set.Icc a b := by
    rintro (i | j)
    · simpa using hbY i
    · simpa using hbZ j
  have h := hoeffding_weighted (μ := μ) (X := Sum.elim Y Z) h_indep hXm
    (a := fun _ => a) (b := fun _ => b) (fun _ => hab) hb
    (lam := Sum.elim (fun _ : ι₁ => ((Fintype.card ι₁ : ℝ))⁻¹)
      (fun _ : ι₂ => -(((Fintype.card ι₂ : ℝ))⁻¹))) ht
  
  have hω : ∀ ω : Ω, (∑ k : ι₁ ⊕ ι₂,
        Sum.elim (fun _ : ι₁ => ((Fintype.card ι₁ : ℝ))⁻¹)
          (fun _ : ι₂ => -(((Fintype.card ι₂ : ℝ))⁻¹)) k *
          (Sum.elim Y Z k ω - μ[Sum.elim Y Z k]))
      = sampleMean Y ω - sampleMean Z ω - (meanX Y μ - meanX Z μ) := by
    intro ω
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [sum_inv_mul_sub_eq Y μ ω]
    have hZ : (∑ j : ι₂, (-(((Fintype.card ι₂ : ℝ))⁻¹)) * (Z j ω - μ[Z j]))
        = -(sampleMean Z ω - meanX Z μ) := by
      simp only [neg_mul, Finset.sum_neg_distrib, sum_inv_mul_sub_eq Z μ ω]
    rw [hZ]
    ring
  have hset : {ω | t ≤ ∑ k : ι₁ ⊕ ι₂,
        Sum.elim (fun _ : ι₁ => ((Fintype.card ι₁ : ℝ))⁻¹)
          (fun _ : ι₂ => -(((Fintype.card ι₂ : ℝ))⁻¹)) k *
          (Sum.elim Y Z k ω - μ[Sum.elim Y Z k])}
      = {ω | t ≤ sampleMean Y ω - sampleMean Z ω - (meanX Y μ - meanX Z μ)} := by
    ext ω
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hω ω]
  
  have hsum : (∑ k : ι₁ ⊕ ι₂,
        Sum.elim (fun _ : ι₁ => ((Fintype.card ι₁ : ℝ))⁻¹)
            (fun _ : ι₂ => -(((Fintype.card ι₂ : ℝ))⁻¹)) k ^ 2 *
          ((fun _ => b) k - (fun _ => a) k) ^ 2)
      = (((Fintype.card ι₁ : ℝ)⁻¹ + (Fintype.card ι₂ : ℝ)⁻¹) * (b - a) ^ 2) := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hm : ((Fintype.card ι₁ : ℝ)) ≠ 0 := card_ne_zero
    have hn : ((Fintype.card ι₂ : ℝ)) ≠ 0 := card_ne_zero
    field_simp
  calc μ.real {ω | t ≤ sampleMean Y ω - sampleMean Z ω - (meanX Y μ - meanX Z μ)}
      = μ.real {ω | t ≤ ∑ k : ι₁ ⊕ ι₂,
          Sum.elim (fun _ : ι₁ => ((Fintype.card ι₁ : ℝ))⁻¹)
            (fun _ : ι₂ => -(((Fintype.card ι₂ : ℝ))⁻¹)) k *
            (Sum.elim Y Z k ω - μ[Sum.elim Y Z k])} := by rw [hset]
    _ ≤ Real.exp (-(2 * t ^ 2 / ∑ k : ι₁ ⊕ ι₂,
          Sum.elim (fun _ : ι₁ => ((Fintype.card ι₁ : ℝ))⁻¹)
              (fun _ : ι₂ => -(((Fintype.card ι₂ : ℝ))⁻¹)) k ^ 2 *
            ((fun _ => b) k - (fun _ => a) k) ^ 2)) := h
    _ = Real.exp (-(2 * t ^ 2 /
          (((Fintype.card ι₁ : ℝ)⁻¹ + (Fintype.card ι₂ : ℝ)⁻¹) * (b - a) ^ 2))) := by
        rw [hsum]

end Hoeffding

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Hoeffding

variable {Ω : Type*} [MeasurableSpace Ω]
variable {μ : Measure Ω}

lemma nnreal_coe_mk' : ∀ (x : ℝ) (hx : 0 ≤ x), ((⟨x, hx⟩ : ℝ≥0) : ℝ) = x := fun _ _ => rfl

omit [MeasurableSpace Ω] in

theorem exp_weighted_sum_le {N : ℕ} {T : Fin N → Ω → ℝ} {p : Fin N → ℝ} {h : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (ω : Ω) :
    Real.exp (h * ∑ i, p i * T i ω) ≤ ∑ i, p i * Real.exp (h * T i ω) := by
  have hJ := exp_jensen (s := Finset.univ) (p := p) (x := fun i => h * T i ω)
    (fun i _ => hp i) (by simpa using hp1)
  have harg : ∑ i, p i * (h * T i ω) = h * ∑ i, p i * T i ω := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  simpa only [harg] using hJ

theorem dep_sum_bound [IsProbabilityMeasure μ] {N : ℕ} {T : Fin N → Ω → ℝ} {p : Fin N → ℝ}
    {t h : ℝ} (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (hh : 0 < h)
    (hint : ∀ i, Integrable (fun ω => Real.exp (h * T i ω)) μ) :
    μ.real {ω | t ≤ ∑ i, p i * T i ω} ≤ ∑ i, p i * mgf (fun ω => T i ω - t) μ h := by
  
  set g : Ω → ℝ := fun ω => ∑ i, p i * Real.exp (h * T i ω) with hg
  have hg_int : Integrable g μ := by
    rw [hg]
    exact integrable_finsetSum _ fun i _ => (hint i).const_mul (p i)
  have hg_nn : 0 ≤ᵐ[μ] g := ae_of_all _ fun ω => by
    rw [hg]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (Real.exp_pos _).le
  have hJ : ∀ ω, Real.exp (h * ∑ i, p i * T i ω) ≤ g ω := fun ω => by
    rw [hg]
    exact exp_weighted_sum_le hp hp1 ω
  
  have hsub : {ω | t ≤ ∑ i, p i * T i ω} ⊆ {ω | Real.exp (h * t) ≤ g ω} := by
    intro ω hω
    exact le_trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω hh.le)) (hJ ω)
  have hmarkov : Real.exp (h * t) * μ.real {ω | Real.exp (h * t) ≤ g ω} ≤ ∫ ω, g ω ∂μ :=
    mul_meas_ge_le_integral_of_nonneg hg_nn hg_int _
  have hstep : μ.real {ω | Real.exp (h * t) ≤ g ω} ≤ (∫ ω, g ω ∂μ) / Real.exp (h * t) := by
    rw [le_div_iff₀ (Real.exp_pos _), mul_comm]
    exact hmarkov
  have hstep2 : μ.real {ω | t ≤ ∑ i, p i * T i ω} ≤ (∫ ω, g ω ∂μ) / Real.exp (h * t) :=
    (measureReal_mono hsub (measure_ne_top _ _)).trans hstep
  
  have hIntG : ∫ ω, g ω ∂μ = ∑ i, p i * ∫ ω, Real.exp (h * T i ω) ∂μ := by
    rw [hg]
    rw [integral_finsetSum (Finset.univ)]
    · exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
    · exact fun i _ => (hint i).const_mul (p i)
  have hmgf : ∀ i, mgf (fun ω => T i ω - t) μ h
      = Real.exp (-(h * t)) * ∫ ω, Real.exp (h * T i ω) ∂μ := by
    intro i
    have hpt : ∀ ω, Real.exp (h * (T i ω - t)) = Real.exp (-(h * t)) * Real.exp (h * T i ω) := by
      intro ω
      rw [show h * (T i ω - t) = -(h * t) + h * T i ω by ring, Real.exp_add]
    calc mgf (fun ω => T i ω - t) μ h
        = ∫ ω, Real.exp (-(h * t)) * Real.exp (h * T i ω) ∂μ := by
          simp only [mgf]
          exact integral_congr_ae (ae_of_all _ hpt)
      _ = Real.exp (-(h * t)) * ∫ ω, Real.exp (h * T i ω) ∂μ := by
          rw [integral_const_mul]
  have hfin : (∑ i, p i * ∫ ω, Real.exp (h * T i ω) ∂μ) / Real.exp (h * t)
      = ∑ i, p i * mgf (fun ω => T i ω - t) μ h := by
    rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hmgf i, ← Real.exp_neg]
    ring
  rw [hIntG] at hstep2
  exact hstep2.trans_eq hfin

theorem dep_sum_bound_chernoff [IsProbabilityMeasure μ] {N : ℕ} {T : Fin N → Ω → ℝ}
    {p : Fin N → ℝ} {t h : ℝ} (hh : 0 < h)
    (hT : Integrable (fun ω => Real.exp (h * ∑ i, p i * T i ω)) μ) :
    μ.real {ω | t ≤ ∑ i, p i * T i ω} ≤
      Real.exp (-(h * t)) * mgf (fun ω => ∑ i, p i * T i ω) μ h := by
  simpa only [neg_mul] using
    measure_ge_le_exp_mul_mgf (X := fun ω => ∑ i, p i * T i ω) t hh.le hT

theorem hasSubgaussianMGF_sum_sub [IsProbabilityMeasure μ] {ι : Type*} [Fintype ι]
    {Y : ι → Ω → ℝ} {a b : ℝ}
    (hYm : ∀ j, AEMeasurable (Y j) μ)
    (hYb : ∀ j, ∀ᵐ ω ∂μ, Y j ω ∈ Set.Icc a b)
    (h_indep : iIndepFun Y μ) :
    HasSubgaussianMGF (fun ω => ∑ j, (Y j ω - μ[Y j])) (∑ _j : ι, (‖b - a‖₊ / 2) ^ 2) μ := by
  classical
  have hcenter : iIndepFun (fun j ω => Y j ω - μ[Y j]) μ := by
    have h' := h_indep.comp (fun (j : ι) (y : ℝ) => y - μ[Y j])
      (fun j => measurable_id.sub_const (μ[Y j]))
    have hfun : (fun (j : ι) => (fun y : ℝ => y - μ[Y j]) ∘ Y j)
        = fun j ω => Y j ω - μ[Y j] := by
      funext j ω
      rfl
    rwa [hfun] at h'
  have hsub : ∀ j, HasSubgaussianMGF (fun ω => Y j ω - μ[Y j]) ((‖b - a‖₊ / 2) ^ 2) μ :=
    fun j => hasSubgaussianMGF_of_mem_Icc (hYm j) (hYb j)
  simpa using (HasSubgaussianMGF.sum_of_iIndepFun hcenter (s := Finset.univ)
    (c := fun _ : ι => (‖b - a‖₊ / 2) ^ 2) (fun j _ => hsub j))

lemma coe_sum_sq_half_sub (hab : a < b) {ι : Type*} [Fintype ι] :
    (((∑ _j : ι, (‖b - a‖₊ / 2) ^ 2 : ℝ≥0)) : ℝ)
      = (Fintype.card ι : ℝ) * (((b - a) / 2) ^ 2) := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  push_cast
  rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hab)]

theorem mgf_weighted_sum_sub_le [IsProbabilityMeasure μ] {ι : Type*} [Fintype ι]
    {Y : ι → Ω → ℝ} {a b : ℝ} (hab : a < b)
    (hYm : ∀ j, AEMeasurable (Y j) μ)
    (hYb : ∀ j, ∀ᵐ ω ∂μ, Y j ω ∈ Set.Icc a b)
    (h_indep : iIndepFun Y μ) (c h : ℝ) :
    mgf (fun ω => c * (∑ j, Y j ω - ∑ j, μ[Y j])) μ h ≤
      Real.exp (h ^ 2 * c ^ 2 * (Fintype.card ι : ℝ) * (b - a) ^ 2 / 8) := by
  have hscale : mgf (fun ω => c * (∑ j, Y j ω - ∑ j, μ[Y j])) μ h
      = mgf (fun ω => ∑ j, (Y j ω - μ[Y j])) μ (c * h) := by
    simp only [mgf]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    show Real.exp (h * (c * (∑ j, Y j ω - ∑ j, μ[Y j])))
      = Real.exp ((c * h) * ∑ j, (Y j ω - μ[Y j]))
    have hD : (∑ j, (Y j ω - μ[Y j])) = ∑ j, Y j ω - ∑ j, μ[Y j] := by
      simp only [Finset.sum_sub_distrib]
    rw [hD]
    rw [show h * (c * (∑ j, Y j ω - ∑ j, μ[Y j]))
      = (c * h) * (∑ j, Y j ω - ∑ j, μ[Y j]) by ring]
  rw [hscale]
  have hle := (hasSubgaussianMGF_sum_sub hYm hYb h_indep).mgf_le (c * h)
  have hEq : Real.exp ((((∑ _j : ι, (‖b - a‖₊ / 2) ^ 2 : ℝ≥0)) : ℝ) * (c * h) ^ 2 / 2)
      = Real.exp (h ^ 2 * c ^ 2 * (Fintype.card ι : ℝ) * (b - a) ^ 2 / 8) := by
    rw [coe_sum_sq_half_sub hab]
    congr 1
    ring
  exact hle.trans_eq hEq

theorem integrable_exp_weighted_sum_sub [IsProbabilityMeasure μ] {ι : Type*} [Fintype ι]
    {Y : ι → Ω → ℝ} {a b : ℝ}
    (hYm : ∀ j, AEMeasurable (Y j) μ)
    (hYb : ∀ j, ∀ᵐ ω ∂μ, Y j ω ∈ Set.Icc a b)
    (h_indep : iIndepFun Y μ) (c h : ℝ) :
    Integrable (fun ω => Real.exp (h * (c * (∑ j, Y j ω - ∑ j, μ[Y j])))) μ := by
  have hint := (hasSubgaussianMGF_sum_sub hYm hYb h_indep).integrable_exp_mul (c * h)
  refine Integrable.congr hint (ae_of_all _ fun ω => ?_)
  show Real.exp (c * h * ∑ j, (Y j ω - μ[Y j]))
      = Real.exp (h * (c * (∑ j, Y j ω - ∑ j, μ[Y j])))
  have hD : (∑ j, (Y j ω - μ[Y j])) = ∑ j, Y j ω - ∑ j, μ[Y j] := by
    simp only [Finset.sum_sub_distrib]
  rw [hD]
  rw [show c * h * (∑ j, Y j ω - ∑ j, μ[Y j])
    = h * (c * (∑ j, Y j ω - ∑ j, μ[Y j])) by ring]

theorem mgf_sub_const (X : Ω → ℝ) (c h : ℝ) :
    mgf (fun ω => X ω - c) μ h = Real.exp (-(h * c)) * mgf X μ h := by
  have hpt : ∀ ω, Real.exp (h * (X ω - c)) = Real.exp (-(h * c)) * Real.exp (h * X ω) := by
    intro ω
    rw [show h * (X ω - c) = -(h * c) + h * X ω by ring, Real.exp_add]
  simp only [mgf]
  rw [show (fun ω => Real.exp (h * (X ω - c)))
      = fun ω => Real.exp (-(h * c)) * Real.exp (h * X ω) from funext hpt]
  rw [integral_const_mul]

theorem dep_sum_hoeffding_scaled [IsProbabilityMeasure μ] {N k : ℕ} (hk : 0 < k)
    {Y : Fin N → Fin k → Ω → ℝ} {p : Fin N → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (h_indep : ∀ i, iIndepFun (Y i) μ)
    (hYm : ∀ i j, AEMeasurable (Y i j) μ)
    {a b : ℝ} (hab : a < b) (hYb : ∀ i j, ∀ᵐ ω ∂μ, Y i j ω ∈ Set.Icc a b)
    {c : ℝ} (hc : 0 < c) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ ∑ i, p i * (c * (∑ j, Y i j ω - ∑ j, μ[Y i j]))} ≤
      Real.exp (-(2 * t ^ 2 / (c ^ 2 * (k : ℝ) * (b - a) ^ 2))) := by
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hba : 0 < (b - a) ^ 2 := pow_pos (sub_pos.mpr hab) 2
  set h : ℝ := 4 * t / (c ^ 2 * (k : ℝ) * (b - a) ^ 2) with hh
  have hhpos : 0 < h := by rw [hh]; positivity
  have hmain : μ.real {ω | t ≤ ∑ i, p i * (c * (∑ j, Y i j ω - ∑ j, μ[Y i j]))} ≤
      ∑ i, p i * mgf (fun ω => c * (∑ j, Y i j ω - ∑ j, μ[Y i j]) - t) μ h :=
    dep_sum_bound hp hp1 hhpos
      (fun i => integrable_exp_weighted_sum_sub (hYm i) (hYb i) (h_indep i) c h)
  have hterm : ∀ i, p i * mgf (fun ω => c * (∑ j, Y i j ω - ∑ j, μ[Y i j]) - t) μ h
      ≤ p i * Real.exp (-(2 * t ^ 2 / (c ^ 2 * (k : ℝ) * (b - a) ^ 2))) := by
    intro i
    have hm1 : mgf (fun ω => c * (∑ j, Y i j ω - ∑ j, μ[Y i j]) - t) μ h
        = Real.exp (-(h * t)) *
            mgf (fun ω => c * (∑ j, Y i j ω - ∑ j, μ[Y i j])) μ h :=
      mgf_sub_const _ t h
    rw [hm1]
    have hm2 : mgf (fun ω => c * (∑ j, Y i j ω - ∑ j, μ[Y i j])) μ h
        ≤ Real.exp (h ^ 2 * c ^ 2 * (Fintype.card (Fin k) : ℝ) * (b - a) ^ 2 / 8) :=
      mgf_weighted_sum_sub_le hab (hYm i) (hYb i) (h_indep i) c h
    have hcard : (Fintype.card (Fin k) : ℝ) = (k : ℝ) := by simp
    rw [hcard] at hm2
    have hexp : Real.exp (-(h * t)) *
        Real.exp (h ^ 2 * c ^ 2 * (k : ℝ) * (b - a) ^ 2 / 8)
        = Real.exp (-(2 * t ^ 2 / (c ^ 2 * (k : ℝ) * (b - a) ^ 2))) := by
      rw [← Real.exp_add]
      congr 1
      rw [hh]
      have hne : c ^ 2 * (k : ℝ) * (b - a) ^ 2 ≠ 0 := by positivity
      field_simp
      ring
    calc p i * (Real.exp (-(h * t)) *
          mgf (fun ω => c * (∑ j, Y i j ω - ∑ j, μ[Y i j])) μ h)
        ≤ p i * (Real.exp (-(h * t)) *
            Real.exp (h ^ 2 * c ^ 2 * (k : ℝ) * (b - a) ^ 2 / 8)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm2 (Real.exp_pos _).le) (hp i)
      _ = p i * Real.exp (-(2 * t ^ 2 / (c ^ 2 * (k : ℝ) * (b - a) ^ 2))) := by rw [hexp]
  have hsumle := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
  have hcollapse : ∑ i, p i * Real.exp (-(2 * t ^ 2 / (c ^ 2 * (k : ℝ) * (b - a) ^ 2)))
      = Real.exp (-(2 * t ^ 2 / (c ^ 2 * (k : ℝ) * (b - a) ^ 2))) := by
    rw [← Finset.sum_mul, hp1, one_mul]
  exact hmain.trans (hsumle.trans_eq hcollapse)

theorem dep_sum_hoeffding [IsProbabilityMeasure μ] {N k : ℕ} (hk : 0 < k)
    {Y : Fin N → Fin k → Ω → ℝ} {p : Fin N → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (h_indep : ∀ i, iIndepFun (Y i) μ)
    (hYm : ∀ i j, AEMeasurable (Y i j) μ)
    {a b : ℝ} (hab : a < b) (hYb : ∀ i j, ∀ᵐ ω ∂μ, Y i j ω ∈ Set.Icc a b)
    {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ ∑ i, p i * ((k : ℝ)⁻¹ * (∑ j, Y i j ω - ∑ j, μ[Y i j]))} ≤
      Real.exp (-(2 * (k : ℝ) * t ^ 2 / (b - a) ^ 2)) := by
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have h := dep_sum_hoeffding_scaled (μ := μ) hk hp hp1 h_indep hYm hab hYb
    (c := (k : ℝ)⁻¹) (by positivity) ht
  refine h.trans_eq ?_
  congr 1
  have hkne : (k : ℝ) ≠ 0 := ne_of_gt hkR
  field_simp

theorem dep_sum_hoeffding_raw [IsProbabilityMeasure μ] {N k : ℕ} (hk : 0 < k)
    {Y : Fin N → Fin k → Ω → ℝ} {p : Fin N → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (h_indep : ∀ i, iIndepFun (Y i) μ)
    (hYm : ∀ i j, AEMeasurable (Y i j) μ)
    {a b : ℝ} (hab : a < b) (hYb : ∀ i j, ∀ᵐ ω ∂μ, Y i j ω ∈ Set.Icc a b)
    {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ ∑ i, p i * (∑ j, Y i j ω - ∑ j, μ[Y i j])} ≤
      Real.exp (-(2 * t ^ 2 / ((k : ℝ) * (b - a) ^ 2))) := by
  have h := dep_sum_hoeffding_scaled (μ := μ) hk hp hp1 h_indep hYm hab hYb
    (c := 1) one_pos ht
  simpa using h

lemma nat_mul_le_iff_le_div {x y : ℝ} {n : ℕ} (hn : 0 < n) :
    (n : ℝ) * x ≤ y ↔ x ≤ y / (n : ℝ) := by
  rw [le_div_iff₀ (by exact_mod_cast hn)]
  constructor <;> intro h <;> linarith

theorem m_dependent_chernoff [IsProbabilityMeasure μ] {r : ℕ} {m : Fin r → ℕ}
    {Y : ∀ i : Fin r, Fin (m i) → Ω → ℝ} {p : Fin r → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (h_indep : ∀ i, iIndepFun (Y i) μ)
    (hYm : ∀ i j, AEMeasurable (Y i j) μ)
    {a b : ℝ} (_hab : a < b) (hYb : ∀ i j, ∀ᵐ ω ∂μ, Y i j ω ∈ Set.Icc a b)
    {n : ℕ} (hn : 0 < n) {S : Ω → ℝ}
    (hrep : ∀ ω, (S ω - μ[S]) / (n : ℝ)
      = ∑ i, p i * ((∑ j, Y i j ω - ∑ j, μ[Y i j]) / (m i : ℝ)))
    {t h : ℝ} (_ht : 0 < t) (hh : 0 < h) :
    μ.real {ω | (n : ℝ) * t ≤ S ω - μ[S]} ≤
      ∑ i, p i * (Real.exp (-(h * t)) *
        mgf (fun ω => (∑ j, Y i j ω - ∑ j, μ[Y i j]) / (m i : ℝ)) μ h) := by
  have hset : {ω | (n : ℝ) * t ≤ S ω - μ[S]}
      = {ω | t ≤ ∑ i, p i * ((∑ j, Y i j ω - ∑ j, μ[Y i j]) / (m i : ℝ))} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [nat_mul_le_iff_le_div hn, hrep ω]
  rw [hset]
  have hmain : μ.real {ω | t ≤ ∑ i, p i *
        ((∑ j, Y i j ω - ∑ j, μ[Y i j]) / (m i : ℝ))} ≤
      ∑ i, p i * mgf (fun ω =>
        (∑ j, Y i j ω - ∑ j, μ[Y i j]) / (m i : ℝ) - t) μ h :=
    dep_sum_bound (μ := μ) hp hp1 hh
    (fun i => by
      simpa only [div_eq_inv_mul] using
        integrable_exp_weighted_sum_sub (hYm i) (hYb i) (h_indep i) ((m i : ℝ)⁻¹) h)
  refine hmain.trans_eq ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mgf_sub_const]

theorem m_dependent_bound [IsProbabilityMeasure μ] {r n k : ℕ}
    (_hr : 0 < r) (hk : 0 < k) (hn : 0 < n) {m : Fin r → ℕ} (hmcard : ∀ i, k ≤ m i)
    {Y : ∀ i : Fin r, Fin (m i) → Ω → ℝ} {p : Fin r → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (h_indep : ∀ i, iIndepFun (Y i) μ)
    (hYm : ∀ i j, AEMeasurable (Y i j) μ)
    {a b : ℝ} (hab : a < b) (hYb : ∀ i j, ∀ᵐ ω ∂μ, Y i j ω ∈ Set.Icc a b)
    {S : Ω → ℝ}
    (hrep : ∀ ω, (S ω - μ[S]) / (n : ℝ)
      = ∑ i, p i * ((∑ j, Y i j ω - ∑ j, μ[Y i j]) / (m i : ℝ)))
    {t : ℝ} (ht : 0 < t) :
    μ.real {ω | (n : ℝ) * t ≤ S ω - μ[S]} ≤
      Real.exp (-(2 * (k : ℝ) * t ^ 2 / (b - a) ^ 2)) := by
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hmpos : ∀ i, 0 < m i := fun i => lt_of_lt_of_le hk (hmcard i)
  have hba : 0 < (b - a) ^ 2 := pow_pos (sub_pos.mpr hab) 2
  set h : ℝ := 4 * (k : ℝ) * t / (b - a) ^ 2 with hh
  have hhpos : 0 < h := by rw [hh]; positivity
  have hmain := m_dependent_chernoff (μ := μ) (m := m) (Y := Y) (p := p) hp hp1
    h_indep hYm hab hYb hn hrep ht hhpos
  have hterm : ∀ i, p i * (Real.exp (-(h * t)) *
        mgf (fun ω => (∑ j, Y i j ω - ∑ j, μ[Y i j]) / (m i : ℝ)) μ h)
      ≤ p i * Real.exp (-(2 * (k : ℝ) * t ^ 2 / (b - a) ^ 2)) := by
    intro i
    have hm1 : mgf (fun ω => (∑ j, Y i j ω - ∑ j, μ[Y i j]) / (m i : ℝ)) μ h
        ≤ Real.exp (h ^ 2 * (b - a) ^ 2 / (8 * (m i : ℝ))) := by
      have h2 := mgf_weighted_sum_sub_le (μ := μ) hab (hYm i) (hYb i) (h_indep i)
        ((m i : ℝ)⁻¹) h
      simp only [div_eq_inv_mul]
      refine h2.trans_eq ?_
      congr 1
      have hcard : (Fintype.card (Fin (m i)) : ℝ) = (m i : ℝ) := by simp
      rw [hcard]
      have hmne : (m i : ℝ) ≠ 0 := by exact_mod_cast (hmpos i).ne'
      field_simp
    have hmk : (k : ℝ) ≤ (m i : ℝ) := by exact_mod_cast hmcard i
    have hexp_le : -(h * t) + h ^ 2 * (b - a) ^ 2 / (8 * (m i : ℝ))
        ≤ -(2 * (k : ℝ) * t ^ 2 / (b - a) ^ 2) := by
      have hstep : h ^ 2 * (b - a) ^ 2 / (8 * (m i : ℝ))
          ≤ h ^ 2 * (b - a) ^ 2 / (8 * (k : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      have heq : -(h * t) + h ^ 2 * (b - a) ^ 2 / (8 * (k : ℝ))
          = -(2 * (k : ℝ) * t ^ 2 / (b - a) ^ 2) := by
        rw [hh]
        have hkne : (k : ℝ) ≠ 0 := ne_of_gt hkR
        have hbane : (b - a) ^ 2 ≠ 0 := ne_of_gt hba
        field_simp
        ring
      linarith
    calc p i * (Real.exp (-(h * t)) *
          mgf (fun ω => (∑ j, Y i j ω - ∑ j, μ[Y i j]) / (m i : ℝ)) μ h)
        ≤ p i * (Real.exp (-(h * t)) *
            Real.exp (h ^ 2 * (b - a) ^ 2 / (8 * (m i : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm1 (Real.exp_pos _).le) (hp i)
      _ = p i * Real.exp (-(h * t) + h ^ 2 * (b - a) ^ 2 / (8 * (m i : ℝ))) := by
          rw [← Real.exp_add]
      _ ≤ p i * Real.exp (-(2 * (k : ℝ) * t ^ 2 / (b - a) ^ 2)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (hp i)
  have hsumle := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
  have hcollapse : ∑ i, p i * Real.exp (-(2 * (k : ℝ) * t ^ 2 / (b - a) ^ 2))
      = Real.exp (-(2 * (k : ℝ) * t ^ 2 / (b - a) ^ 2)) := by
    rw [← Finset.sum_mul, hp1, one_mul]
  exact hmain.trans (hsumle.trans_eq hcollapse)

noncomputable def uStat {n r : ℕ} (g : (Fin r → ℝ) → ℝ) (X : Fin n → Ω → ℝ) : Ω → ℝ :=
  fun ω => (∑ e : Fin r ↪ Fin n, g (fun j => X (e j) ω)) / (Fintype.card (Fin r ↪ Fin n) : ℝ)

theorem u_statistic_bound [IsProbabilityMeasure μ] {N k : ℕ} (hN : 0 < N) (hk : 0 < k)
    {Y : Fin N → Fin k → Ω → ℝ}
    (h_indep : ∀ σ, iIndepFun (Y σ) μ)
    (hYm : ∀ σ j, AEMeasurable (Y σ j) μ)
    {a b : ℝ} (hab : a < b) (hYb : ∀ σ j, ∀ᵐ ω ∂μ, Y σ j ω ∈ Set.Icc a b)
    {U : Ω → ℝ}
    (hrep : ∀ ω, U ω - μ[U] = ∑ σ : Fin N,
      ((N : ℝ))⁻¹ * ((∑ j, Y σ j ω - ∑ j, μ[Y σ j]) / (k : ℝ)))
    {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ U ω - μ[U]} ≤ Real.exp (-(2 * (k : ℝ) * t ^ 2 / (b - a) ^ 2)) := by
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hp : ∀ σ : Fin N, 0 ≤ ((N : ℝ))⁻¹ := fun _ => by positivity
  have hp1 : ∑ _σ : Fin N, ((N : ℝ))⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ (ne_of_gt hNR)]
  have hfun : ∀ (σ : Fin N) (ω : Ω), ((∑ j, Y σ j ω - ∑ j, μ[Y σ j]) / (k : ℝ))
      = (k : ℝ)⁻¹ * (∑ j, Y σ j ω - ∑ j, μ[Y σ j]) := by
    intro σ ω
    rw [div_eq_inv_mul]
  have hset : {ω | t ≤ U ω - μ[U]} = {ω | t ≤ ∑ σ : Fin N, ((N : ℝ))⁻¹ *
      ((k : ℝ)⁻¹ * (∑ j, Y σ j ω - ∑ j, μ[Y σ j]))} := by
    ext ω
    simp only [Set.mem_ofPred_eq, hrep ω, hfun]
  rw [hset]
  exact dep_sum_hoeffding (μ := μ) hk hp hp1 h_indep hYm hab hYb ht

end Hoeffding

open Finset
open scoped BigOperators

namespace Hoeffding

noncomputable section

def uStatEmb {n r : ℕ} (x : Fin n → ℝ) (g : (Fin r → ℝ) → ℝ) : ℝ :=
  (∑ e : Fin r ↪ Fin n, g (fun k => x (e k))) / (Fintype.card (Fin r ↪ Fin n) : ℝ)

def Vblock {n r : ℕ} (x : Fin n → ℝ) (g : (Fin r → ℝ) → ℝ) (j : ℕ)
    (hj : j < n / r) : ℝ :=
  g (fun l : Fin r => x ⟨j * r + l.val, by
    have hj1 : j + 1 ≤ n / r := Nat.succ_le_of_lt hj
    have hmul : (j + 1) * r ≤ (n / r) * r := Nat.mul_le_mul_right r hj1
    have hle : (n / r) * r ≤ n := Nat.div_mul_le_self n r
    have h2 : (j + 1) * r ≤ n := le_trans hmul hle
    calc j * r + l.val < j * r + r := Nat.add_lt_add_left l.isLt _
      _ = (j + 1) * r := by ring
      _ ≤ n := h2⟩)

def Vstat {n r : ℕ} (x : Fin n → ℝ) (g : (Fin r → ℝ) → ℝ) : ℝ :=
  (∑ j ∈ (Finset.range (n / r)).attach, Vblock x g j.1 (Finset.mem_range.mp j.2)) /
    (n / r : ℝ)

def uStat2 {m n r s : ℕ} (x : Fin m → ℝ) (y : Fin n → ℝ)
    (g : (Fin r → ℝ) → (Fin s → ℝ) → ℝ) : ℝ :=
  (∑ e : Fin r ↪ Fin m, ∑ f : Fin s ↪ Fin n,
      g (fun k => x (e k)) (fun l => y (f l))) /
    ((Fintype.card (Fin r ↪ Fin m) : ℝ) * (Fintype.card (Fin s ↪ Fin n) : ℝ))

def k2 (m n r s : ℕ) : ℕ := min (m / r) (n / s)

def Wstat {n r : ℕ} (x : Fin n → ℝ) (g : (Fin r → ℝ) → ℝ) : ℝ :=
  (∑ f : Fin r → Fin n, g (fun k => x (f k))) / (Fintype.card (Fin r → Fin n) : ℝ)

def gstar2 {n : ℕ} (g : ℝ → ℝ → ℝ) (x1 x2 : ℝ) : ℝ :=
  ((n : ℝ) - 1) / (n : ℝ) * g x1 x2 + 1 / (n : ℝ) * g x1 x1

def gstar3 {n : ℕ} (g : ℝ → ℝ → ℝ → ℝ) (x1 x2 x3 : ℝ) : ℝ :=
  ((n : ℝ) - 1) * ((n : ℝ) - 2) / (n : ℝ) ^ 2 * g x1 x2 x3
    + ((n : ℝ) - 1) / (n : ℝ) ^ 2 * (g x1 x1 x2 + g x1 x2 x1 + g x2 x1 x1)
    + 1 / (n : ℝ) ^ 2 * g x1 x1 x1

def piFinTwoEquiv (α : Type*) : (Fin 2 → α) ≃ α × α where
  toFun f := (f 0, f 1)
  invFun p := fun k => if k = 0 then p.1 else p.2
  left_inv f := by
    funext k
    fin_cases k <;> simp
  right_inv p := by
    simp

theorem Wstat_two_eq {n : ℕ} (hn : 1 < n) (x : Fin n → ℝ) (g : ℝ → ℝ → ℝ) :
    Wstat x (fun p : Fin 2 → ℝ => g (p 0) (p 1))
      = (∑ i, ∑ j ∈ Finset.univ.erase i, gstar2 (n := n) g (x i) (x j))
          / ((n : ℝ) * ((n : ℝ) - 1)) := by
  have hn1 : (0:ℝ) < (n : ℝ) - 1 := by
    have : (1:ℝ) < (n : ℝ) := by exact_mod_cast hn
    linarith
  have hnpos : (0:ℝ) < (n : ℝ) := by positivity
  have hn1ne : (n : ℝ) - 1 ≠ 0 := ne_of_gt hn1
  set A := ∑ i, ∑ j ∈ Finset.univ.erase i, g (x i) (x j) with hA
  set D := ∑ i, g (x i) (x i) with hD
  
  have hcard2 : ∀ i : Fin n, ((Finset.univ.erase i).card : ℝ) = (n : ℝ) - 1 := by
    intro i
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (le_of_lt hn)]
    norm_num
  
  have hsplit : (∑ i, ∑ j, g (x i) (x j)) = A + D := by
    have h : ∀ i : Fin n, ∑ j, g (x i) (x j)
        = (∑ j ∈ Finset.univ.erase i, g (x i) (x j)) + g (x i) (x i) := by
      intro i
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    simp only [h]
    rw [Finset.sum_add_distrib]
  
  have hgs : (∑ i, ∑ j ∈ Finset.univ.erase i, gstar2 (n := n) g (x i) (x j))
      = ((n : ℝ) - 1) / (n : ℝ) * A + 1 / (n : ℝ) * (((n : ℝ) - 1) * D) := by
    have hterm : ∀ i : Fin n, ∑ j ∈ Finset.univ.erase i, gstar2 (n := n) g (x i) (x j)
        = ((n : ℝ) - 1) / (n : ℝ) * (∑ j ∈ Finset.univ.erase i, g (x i) (x j))
          + 1 / (n : ℝ) * (((n : ℝ) - 1) * g (x i) (x i)) := by
      intro i
      unfold gstar2
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      rw [show ∑ j ∈ Finset.univ.erase i, g (x i) (x i)
          = ((Finset.univ.erase i).card : ℝ) * g (x i) (x i) by
        rw [Finset.sum_const, nsmul_eq_mul]]
      rw [hcard2 i]
    have h1 : (∑ i : Fin n, ((n : ℝ) - 1) / (n : ℝ)
        * (∑ j ∈ Finset.univ.erase i, g (x i) (x j))) = ((n : ℝ) - 1) / (n : ℝ) * A := by
      rw [← Finset.mul_sum, hA]
    have h2 : (∑ i : Fin n, 1 / (n : ℝ) * (((n : ℝ) - 1) * g (x i) (x i)))
        = 1 / (n : ℝ) * (((n : ℝ) - 1) * D) := by
      rw [← Finset.mul_sum, ← Finset.mul_sum, hD]
    calc (∑ i, ∑ j ∈ Finset.univ.erase i, gstar2 (n := n) g (x i) (x j))
        = ∑ i, (((n : ℝ) - 1) / (n : ℝ) * (∑ j ∈ Finset.univ.erase i, g (x i) (x j))
            + 1 / (n : ℝ) * (((n : ℝ) - 1) * g (x i) (x i))) :=
          Finset.sum_congr rfl fun i _ => hterm i
      _ = ((n : ℝ) - 1) / (n : ℝ) * A + 1 / (n : ℝ) * (((n : ℝ) - 1) * D) := by
          rw [Finset.sum_add_distrib, h1, h2]
  
  have hWval : Wstat x (fun p : Fin 2 → ℝ => g (p 0) (p 1))
      = ((∑ i, ∑ j, g (x i) (x j))) / ((n : ℝ) ^ 2) := by
    unfold Wstat
    have hnum : (∑ f : Fin 2 → Fin n, g (x (f 0)) (x (f 1)))
        = ∑ i, ∑ j, g (x i) (x j) := by
      have h1 : (∑ f : Fin 2 → Fin n, g (x (f 0)) (x (f 1)))
          = ∑ p : Fin n × Fin n, g (x p.1) (x p.2) :=
        Fintype.sum_equiv (piFinTwoEquiv (Fin n)) _ _ (fun f => by simp [piFinTwoEquiv])
      have h2 : (∑ p : Fin n × Fin n, g (x p.1) (x p.2))
          = ∑ i, ∑ j, g (x i) (x j) := by
        simpa using Fintype.sum_prod_type (fun p : Fin n × Fin n => g (x p.1) (x p.2))
      exact h1.trans h2
    have hcard : (Fintype.card (Fin 2 → Fin n) : ℝ) = (n : ℝ) ^ 2 := by
      rw [Fintype.card_fun]
      simp [Finset.prod_const, Finset.card_univ]
    rw [hnum, hcard]
  
  have hRval : (∑ i, ∑ j ∈ Finset.univ.erase i, gstar2 (n := n) g (x i) (x j))
        / ((n : ℝ) * ((n : ℝ) - 1)) = ((∑ i, ∑ j, g (x i) (x j))) / ((n : ℝ) ^ 2) := by
    rw [hgs, hsplit]
    rw [div_eq_div_iff (by positivity) (by positivity)]
    field_simp
  rw [hWval, hRval]

def Vblock2 {m n r s : ℕ} (x : Fin m → ℝ) (y : Fin n → ℝ)
    (g : (Fin r → ℝ) → (Fin s → ℝ) → ℝ) (j : ℕ) (hj : j < k2 m n r s) :
    ℝ :=
  g (fun a : Fin r => x ⟨j * r + a.val, by
        have hjle : j < m / r := lt_of_lt_of_le hj (min_le_left _ _)
        have hj1 : j + 1 ≤ m / r := Nat.succ_le_of_lt hjle
        have hmul : (j + 1) * r ≤ (m / r) * r := Nat.mul_le_mul_right r hj1
        have hle : (m / r) * r ≤ m := Nat.div_mul_le_self m r
        have h2 : (j + 1) * r ≤ m := le_trans hmul hle
        calc j * r + a.val < j * r + r := Nat.add_lt_add_left a.isLt _
          _ = (j + 1) * r := by ring
          _ ≤ m := h2⟩)
    (fun b : Fin s => y ⟨j * s + b.val, by
        have hjle : j < n / s := lt_of_lt_of_le hj (min_le_right _ _)
        have hj1 : j + 1 ≤ n / s := Nat.succ_le_of_lt hjle
        have hmul : (j + 1) * s ≤ (n / s) * s := Nat.mul_le_mul_right s hj1
        have hle : (n / s) * s ≤ n := Nat.div_mul_le_self n s
        have h2 : (j + 1) * s ≤ n := le_trans hmul hle
        calc j * s + b.val < j * s + s := Nat.add_lt_add_left b.isLt _
          _ = (j + 1) * s := by ring
          _ ≤ n := h2⟩)

def Vstat2 {m n r s : ℕ} (x : Fin m → ℝ) (y : Fin n → ℝ)
    (g : (Fin r → ℝ) → (Fin s → ℝ) → ℝ) : ℝ :=
  (∑ j ∈ (Finset.range (k2 m n r s)).attach, Vblock2 x y g j.1 (Finset.mem_range.mp j.2)) /
    (k2 m n r s : ℝ)

def cvmG (G : ℝ → ℝ) (x1 x2 : ℝ) : ℝ :=
  1 / 3 + G x1 / 2 + G x2 / 2 - max (G x1) (G x2)

def cvmW (F G : ℝ → ℝ) (hG : Monotone G) : ℝ :=
  ∫ x, (F x - G x) ^ 2 ∂(hG.stieltjesFunction.measure)

theorem gstar2_bounds {n : ℕ} (hn : 1 ≤ n) {g : ℝ → ℝ → ℝ} {a b : ℝ}
    (hga : ∀ x1 x2, a ≤ g x1 x2) (hgb : ∀ x1 x2, g x1 x2 ≤ b) (x1 x2 : ℝ) :
    a ≤ gstar2 (n := n) g x1 x2 ∧ gstar2 (n := n) g x1 x2 ≤ b := by
  have hnR : (0:ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn1 : (1:ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hc1 : (0:ℝ) ≤ ((n : ℝ) - 1) / (n : ℝ) := by
    apply div_nonneg
    · linarith
    · linarith
  have hc2 : (0:ℝ) ≤ 1 / (n : ℝ) := by
    apply div_nonneg
    · norm_num
    · linarith
  have hsum : ((n : ℝ) - 1) / (n : ℝ) + 1 / (n : ℝ) = 1 := by
    field_simp
    ring
  have hA : a = ((n : ℝ) - 1) / (n : ℝ) * a + 1 / (n : ℝ) * a := by
    rw [← add_mul, hsum, one_mul]
  constructor
  · unfold gstar2
    rw [hA]
    have h1 := mul_le_mul_of_nonneg_left (hga x1 x2) hc1
    have h2 := mul_le_mul_of_nonneg_left (hga x1 x1) hc2
    linarith
  · unfold gstar2
    have h1 := mul_le_mul_of_nonneg_left (hgb x1 x2) hc1
    have h2 := mul_le_mul_of_nonneg_left (hgb x1 x1) hc2
    have hsum2 : b = ((n : ℝ) - 1) / (n : ℝ) * b + 1 / (n : ℝ) * b := by
      rw [← add_mul, hsum, one_mul]
    rw [hsum2]
    linarith

def permAverage {n : ℕ} (x : Fin n → ℝ) (g : (Fin n → ℝ) → ℝ) : ℝ :=
  (∑ σ : Equiv.Perm (Fin n), g (fun i => x (σ i))) /
    (Fintype.card (Equiv.Perm (Fin n)) : ℝ)

theorem uStatEmb_self_eq_permAverage {n : ℕ} (x : Fin n → ℝ) (g : (Fin n → ℝ) → ℝ) :
    uStatEmb x g = permAverage x g := by
  unfold uStatEmb permAverage
  have hsum : (∑ σ : Equiv.Perm (Fin n), g (fun k => x (σ k)))
      = ∑ e : Fin n ↪ Fin n, g (fun k => x (e k)) := by
    refine Fintype.sum_equiv (Equiv.embeddingEquivOfFinite (Fin n)).symm _ _ ?_
    intro σ
    simp [Equiv.embeddingEquivOfFinite]
  rw [← hsum]
  congr 1
  rw [Fintype.card_congr (Equiv.embeddingEquivOfFinite (Fin n))]

def permAverage2 {m n : ℕ} (x : Fin m → ℝ) (y : Fin n → ℝ)
    (g : (Fin m → ℝ) → (Fin n → ℝ) → ℝ) : ℝ :=
  (∑ σ : Equiv.Perm (Fin m), ∑ τ : Equiv.Perm (Fin n),
      g (fun i => x (σ i)) (fun j => y (τ j))) /
    ((Fintype.card (Equiv.Perm (Fin m)) : ℝ) * (Fintype.card (Equiv.Perm (Fin n)) : ℝ))

theorem uStat2_self_eq_permAverage2 {m n : ℕ} (x : Fin m → ℝ) (y : Fin n → ℝ)
    (g : (Fin m → ℝ) → (Fin n → ℝ) → ℝ) :
    uStat2 x y g = permAverage2 x y g := by
  unfold uStat2 permAverage2
  have hinner : ∀ e : Fin m ↪ Fin m,
      (∑ τ : Equiv.Perm (Fin n), g (fun k => x (e k)) (fun l => y (τ l)))
        = ∑ f : Fin n ↪ Fin n, g (fun k => x (e k)) (fun l => y (f l)) := by
    intro e
    refine Fintype.sum_equiv (Equiv.embeddingEquivOfFinite (Fin n)).symm
      (fun τ : Equiv.Perm (Fin n) => g (fun k => x (e k)) (fun l => y (τ l)))
      (fun f : Fin n ↪ Fin n => g (fun k => x (e k)) (fun l => y (f l))) ?_
    intro τ
    simp
  have hsum : (∑ σ : Equiv.Perm (Fin m), ∑ τ : Equiv.Perm (Fin n),
          g (fun k => x (σ k)) (fun l => y (τ l)))
      = ∑ e : Fin m ↪ Fin m, ∑ f : Fin n ↪ Fin n,
          g (fun k => x (e k)) (fun l => y (f l)) := by
    refine Fintype.sum_equiv (Equiv.embeddingEquivOfFinite (Fin m)).symm
      (fun σ : Equiv.Perm (Fin m) => ∑ τ : Equiv.Perm (Fin n),
        g (fun k => x (σ k)) (fun l => y (τ l)))
      (fun e : Fin m ↪ Fin m => ∑ f : Fin n ↪ Fin n,
        g (fun k => x (e k)) (fun l => y (f l))) ?_
    intro σ
    simpa using hinner (Equiv.toEmbedding σ)
  rw [← hsum]
  congr 1
  rw [Fintype.card_congr (Equiv.embeddingEquivOfFinite (Fin m)),
    Fintype.card_congr (Equiv.embeddingEquivOfFinite (Fin n))]

end

end Hoeffding

open Finset
open scoped BigOperators

namespace Hoeffding

noncomputable section

variable {n r : ℕ}

def blockIdx (j : ℕ) (l : Fin r) (hj : (j + 1) * r ≤ n) : Fin n :=
  ⟨j * r + l.val, by
    have h : j * r + l.val < (j + 1) * r := by
      have := l.isLt
      calc j * r + l.val < j * r + r := Nat.add_lt_add_left this _
        _ = (j + 1) * r := by ring
    exact lt_of_lt_of_le h hj⟩

lemma blockIdx_injective (j : ℕ) (hj : (j + 1) * r ≤ n) :
    Function.Injective (fun l : Fin r => blockIdx j l hj) := by
  intro a b hab
  have h : a.val = b.val := by
    have := congrArg Fin.val hab
    simpa [blockIdx] using Nat.add_left_cancel this
  exact Fin.ext h

def permBlockFun (σ : Equiv.Perm (Fin n)) (j : ℕ) (hj : (j + 1) * r ≤ n) : Fin r → Fin n :=
  fun l => σ (blockIdx j l hj)

lemma permBlockFun_injective (σ : Equiv.Perm (Fin n)) (j : ℕ) (hj : (j + 1) * r ≤ n) :
    Function.Injective (permBlockFun σ j hj) :=
  σ.injective.comp (blockIdx_injective j hj)

def valuePermOfEmb (e e' : Fin r ↪ Fin n) : Equiv.Perm (Fin n) := by
  classical
  exact Equiv.extendSubtype
    ((Equiv.ofInjective (fun l => e l) e.injective).symm.trans
      (Equiv.ofInjective (fun l => e' l) e'.injective))

lemma valuePermOfEmb_apply (e e' : Fin r ↪ Fin n) (l : Fin r) :
    valuePermOfEmb e e' (e l) = e' l := by
  classical
  unfold valuePermOfEmb
  rw [Equiv.extendSubtype_apply_of_mem (x := e l) (hx := ⟨l, rfl⟩)]
  simp only [Equiv.trans_apply, Equiv.ofInjective_symm_apply, Equiv.ofInjective_apply]

lemma fiber_card_eq (j : ℕ) (hj : (j + 1) * r ≤ n) (e e' : Fin r ↪ Fin n) :
    Fintype.card {σ : Equiv.Perm (Fin n) // ∀ l, permBlockFun σ j hj l = e l}
      = Fintype.card {σ : Equiv.Perm (Fin n) // ∀ l, permBlockFun σ j hj l = e' l} := by
  classical
  refine Fintype.card_congr ?_
  set ρ := valuePermOfEmb e e' with hρ
  have hρe : ∀ l, ρ (e l) = e' l := fun l => valuePermOfEmb_apply e e' l
  refine
    { toFun := fun σ => ⟨ρ * σ.1, ?_⟩
      invFun := fun σ => ⟨ρ⁻¹ * σ.1, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro l
    have hσ := σ.2 l
    simp only [permBlockFun, Equiv.Perm.coe_mul, Function.comp_apply] at hσ ⊢
    rw [hσ, hρe l]
  · intro l
    have hσ := σ.2 l
    simp only [permBlockFun, Equiv.Perm.coe_mul, Function.comp_apply] at hσ ⊢
    rw [hσ, ← hρe l]
    simp
  · intro σ
    refine Subtype.ext ?_
    ext l
    simp
  · intro σ
    refine Subtype.ext ?_
    ext l
    simp

lemma block_succ_le {j : ℕ} (hj : j < n / r) : (j + 1) * r ≤ n := by
  have h1 : j + 1 ≤ n / r := Nat.succ_le_of_lt hj
  exact le_trans (Nat.mul_le_mul_right r h1) (Nat.div_mul_le_self n r)

def VblockPerm (x : Fin n → ℝ) (g : (Fin r → ℝ) → ℝ) (σ : Equiv.Perm (Fin n))
    (j : ℕ) (hj : j < n / r) : ℝ :=
  g (fun l : Fin r => x (permBlockFun σ j (block_succ_le hj) l))

def VstatPerm (x : Fin n → ℝ) (g : (Fin r → ℝ) → ℝ) (σ : Equiv.Perm (Fin n)) : ℝ :=
  (∑ j ∈ (Finset.range (n / r)).attach, VblockPerm (n := n) (r := r) x g σ j.1 (Finset.mem_range.mp j.2))
    / (n / r : ℝ)

def permAverageV (x : Fin n → ℝ) (g : (Fin r → ℝ) → ℝ) : ℝ :=
  (∑ σ : Equiv.Perm (Fin n), VstatPerm x g σ) /
    (Fintype.card (Equiv.Perm (Fin n)) : ℝ)

def permEmb (σ : Equiv.Perm (Fin n)) (j : ℕ) (hj : (j + 1) * r ≤ n) : Fin r ↪ Fin n :=
  ⟨permBlockFun σ j hj, permBlockFun_injective σ j hj⟩

def baseEmb (hnr : r ≤ n) : Fin r ↪ Fin n :=
  ⟨fun l => ⟨l.val, lt_of_lt_of_le l.isLt hnr⟩,
    fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩

lemma fiber_card_eq' (j : ℕ) (hj : (j + 1) * r ≤ n) (e e' : Fin r ↪ Fin n) :
    Fintype.card {σ : Equiv.Perm (Fin n) // permEmb σ j hj = e}
      = Fintype.card {σ : Equiv.Perm (Fin n) // permEmb σ j hj = e'} := by
  classical
  refine Fintype.card_congr ?_
  set ρ := valuePermOfEmb e e' with hρ
  have hρe : ∀ l, ρ (e l) = e' l := fun l => valuePermOfEmb_apply e e' l
  refine
    { toFun := fun σ => ⟨ρ * σ.1, ?_⟩
      invFun := fun σ => ⟨ρ⁻¹ * σ.1, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · ext l
    have hσ : σ.1 (blockIdx j l hj) = e l := by
      have := congrFun (congrArg (fun f : Fin r ↪ Fin n => (f : Fin r → Fin n)) σ.2) l
      simpa [permEmb, permBlockFun] using this
    simp only [Function.Embedding.coeFn_mk, permEmb, permBlockFun,
      Equiv.Perm.coe_mul, Function.comp_apply]
    rw [hσ, hρe l]
  · ext l
    have hσ : σ.1 (blockIdx j l hj) = e' l := by
      have := congrFun (congrArg (fun f : Fin r ↪ Fin n => (f : Fin r → Fin n)) σ.2) l
      simpa [permEmb, permBlockFun] using this
    simp only [Function.Embedding.coeFn_mk, permEmb, permBlockFun,
      Equiv.Perm.coe_mul, Function.comp_apply]
    rw [hσ, ← hρe l]
    simp
  · intro σ
    refine Subtype.ext ?_
    ext l
    simp
  · intro σ
    refine Subtype.ext ?_
    ext l
    simp

lemma sum_perm_block {hnr : r ≤ n} (x : Fin n → ℝ) (g : (Fin r → ℝ) → ℝ)
    {j : ℕ} (hj : j < n / r) :
    ∑ σ : Equiv.Perm (Fin n), VblockPerm x g σ j hj
      = (Fintype.card {σ : Equiv.Perm (Fin n) //
            permEmb σ j (block_succ_le hj) = baseEmb hnr} : ℝ)
        * ∑ e : Fin r ↪ Fin n, g (fun l => x (e l)) := by
  classical
  have hmaps : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
      permEmb σ j (block_succ_le hj) ∈ (Finset.univ : Finset (Fin r ↪ Fin n)) := by
    intro σ _; exact Finset.mem_univ _
  rw [← Finset.sum_fiberwise_of_maps_to hmaps
    (f := fun σ => VblockPerm x g σ j hj)]
  have hinner : ∀ e : Fin r ↪ Fin n,
      (∑ σ ∈ (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
          permEmb σ j (block_succ_le hj) = e)), VblockPerm x g σ j hj)
        = (Fintype.card {σ : Equiv.Perm (Fin n) // permEmb σ j (block_succ_le hj) = e} : ℝ)
          * g (fun l => x (e l)) := by
    intro e
    have h1 : ∀ σ ∈ (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
        permEmb σ j (block_succ_le hj) = e)), VblockPerm x g σ j hj = g (fun l => x (e l)) := by
      intro σ hσ
      have hσ' : permEmb σ j (block_succ_le hj) = e := (Finset.mem_filter.mp hσ).2
      unfold VblockPerm
      congr 1
      funext l
      have hfn := congrFun (congrArg (fun f : Fin r ↪ Fin n => (f : Fin r → Fin n)) hσ') l
      simpa [permEmb] using congrArg x hfn
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hc : (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
        permEmb σ j (block_succ_le hj) = e)).card
        = Fintype.card {σ : Equiv.Perm (Fin n) // permEmb σ j (block_succ_le hj) = e} :=
      (Fintype.card_subtype (fun σ : Equiv.Perm (Fin n) =>
        permEmb σ j (block_succ_le hj) = e)).symm
    exact_mod_cast hc
  rw [Finset.sum_congr rfl (fun e _ => hinner e)]
  rw [Finset.sum_congr rfl (fun e _ => by
        rw [show (Fintype.card {σ : Equiv.Perm (Fin n) //
              permEmb σ j (block_succ_le hj) = e} : ℝ)
            = (Fintype.card {σ : Equiv.Perm (Fin n) //
                permEmb σ j (block_succ_le hj) = baseEmb hnr} : ℝ) from by
          exact_mod_cast (fiber_card_eq' j (block_succ_le hj) e (baseEmb hnr))])]
  rw [← Finset.mul_sum]

lemma card_perm_eq {hnr : r ≤ n} {j : ℕ} (hj : j < n / r) :
    (Fintype.card (Equiv.Perm (Fin n)) : ℝ)
      = (Fintype.card (Fin r ↪ Fin n) : ℝ) *
        (Fintype.card {σ : Equiv.Perm (Fin n) //
            permEmb σ j (block_succ_le hj) = baseEmb hnr} : ℝ) := by
  classical
  have hc : (Fintype.card (Σ e : Fin r ↪ Fin n,
      {σ : Equiv.Perm (Fin n) // permEmb σ j (block_succ_le hj) = e}) : ℝ)
      = (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
    exact_mod_cast Fintype.card_congr (Equiv.sigmaFiberEquiv
      (fun σ : Equiv.Perm (Fin n) => permEmb σ j (block_succ_le hj)))
  rw [← hc, Fintype.card_sigma, Nat.cast_sum]
  have hconst : ∀ e : Fin r ↪ Fin n,
      (Fintype.card {σ : Equiv.Perm (Fin n) // permEmb σ j (block_succ_le hj) = e} : ℝ)
        = (Fintype.card {σ : Equiv.Perm (Fin n) //
            permEmb σ j (block_succ_le hj) = baseEmb hnr} : ℝ) := by
    intro e
    exact_mod_cast (fiber_card_eq' j (block_succ_le hj) e (baseEmb hnr))
  rw [Finset.sum_congr rfl (fun e _ => hconst e), Finset.sum_const, Finset.card_univ,
    Fintype.card_embedding_eq, nsmul_eq_mul]
end

end Hoeffding

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Hoeffding

variable {Ω : Type*} [MeasurableSpace Ω]
variable {μ : Measure Ω}

lemma exp_le_one_add_add_sq_div_two_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    Real.exp x ≤ 1 + x + x ^ 2 / 2 := by
  have hF : ∀ y : ℝ, 0 ≤ y → 1 ≤ Real.exp y * (1 - y + y ^ 2 / 2) := by
    intro y hy
    have hderiv : ∀ t : ℝ,
        HasDerivAt (fun t : ℝ => Real.exp t * (1 - t + t ^ 2 / 2))
          (Real.exp t * (t ^ 2 / 2)) t := by
      intro t
      have h1 : HasDerivAt (fun t : ℝ => 1 - t + t ^ 2 / 2) (-1 + t) t := by
        have h := ((hasDerivAt_const (x := t) (c := (1 : ℝ))).sub (hasDerivAt_id t)).add
          ((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ))
        have hfun : (fun t : ℝ => 1 - t + t ^ 2 / 2) =
            ((fun _ => (1:ℝ)) - id + fun y => 1/2 * y^2) := by
          funext s; simp only [Pi.sub_apply, Pi.add_apply, id]; ring
        have hval : (-1 + t : ℝ) = (0 - 1) + 1 / 2 * ((2:ℕ) * t ^ (2-1)) := by
          push_cast; ring
        rw [hfun, hval]
        exact h
      have h2 := (Real.hasDerivAt_exp t).mul h1
      convert h2 using 1
      ring
    have hmono : MonotoneOn (fun t : ℝ => Real.exp t * (1 - t + t ^ 2 / 2)) (Set.Ici 0) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) (by fun_prop)
        (fun t _ => (hderiv t).hasDerivWithinAt) ?_
      intro t ht
      have ht0 : 0 ≤ t := interior_subset ht
      have hpos : 0 ≤ Real.exp t * (t ^ 2 / 2) := by positivity
      simpa using hpos
    have h0 : (fun t : ℝ => Real.exp t * (1 - t + t ^ 2 / 2)) 0 = 1 := by norm_num
    have hmem0 : (0:ℝ) ∈ Set.Ici 0 := Set.mem_Ici.2 le_rfl
    have hmemy : y ∈ Set.Ici 0 := Set.mem_Ici.2 hy
    have := hmono hmem0 hmemy hy
    rw [h0] at this
    exact this
  have hy : (0 : ℝ) ≤ -x := by linarith
  have h := hF (-x) hy
  have hexp : Real.exp (-x) * (1 - (-x) + (-x) ^ 2 / 2)
      = Real.exp (-x) * (1 + x + x ^ 2 / 2) := by ring
  rw [hexp] at h
  have hpos : 0 < Real.exp (-x) := Real.exp_pos _
  have hx' : Real.exp x = (Real.exp (-x))⁻¹ := by
    rw [← Real.exp_neg, neg_neg]
  rw [hx', inv_le_iff_one_le_mul₀ hpos]
  simpa [mul_comm] using h

lemma exp_mul_sub_two_add_nonneg {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ Real.exp s * (s - 2) + s + 2 := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Real.exp t * (t - 2) + t + 2)
      (Real.exp t * (t - 1) + 1) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => t - 2) 1 t := (hasDerivAt_id t).sub_const 2
    have h2 : HasDerivAt (fun t : ℝ => Real.exp t * (t - 2))
        (Real.exp t * (t - 2) + Real.exp t * 1) t :=
      (Real.hasDerivAt_exp t).mul h1
    have h3 : HasDerivAt (fun t : ℝ => Real.exp t * (t - 2) + t + 2)
        (Real.exp t * (t - 2) + Real.exp t * 1 + 1) t := by
      have h' := (h2.add (hasDerivAt_id t)).add_const 2
      simpa [Pi.add_apply] using h'
    convert h3 using 1
    ring
  have hderiv2 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Real.exp t * (t - 1) + 1)
      (Real.exp t * (t - 1) + Real.exp t) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => t - 1) 1 t := (hasDerivAt_id t).sub_const 1
    have h2 : HasDerivAt (fun t : ℝ => Real.exp t * (t - 1))
        (Real.exp t * (t - 1) + Real.exp t * 1) t :=
      (Real.hasDerivAt_exp t).mul h1
    have h' := h2.add_const 1
    simpa [Pi.add_apply] using h'
  have hmono1 : MonotoneOn (fun t : ℝ => Real.exp t * (t - 1) + 1) (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) (by fun_prop)
      (fun t _ => (hderiv2 t).hasDerivWithinAt) ?_
    intro t ht
    have ht0 : 0 ≤ t := interior_subset ht
    have hpos : 0 ≤ Real.exp t * (t - 1) + Real.exp t := by
      have heq : Real.exp t * (t - 1) + Real.exp t = Real.exp t * t := by ring
      rw [heq]; positivity
    simpa using hpos
  have h1 : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.exp t * (t - 1) + 1 := by
    intro t ht
    have hmem0 : (0:ℝ) ∈ Set.Ici 0 := Set.mem_Ici.2 le_rfl
    have hmemy : t ∈ Set.Ici 0 := Set.mem_Ici.2 ht
    have := hmono1 hmem0 hmemy ht
    simpa using this
  have hmono2 : MonotoneOn (fun t : ℝ => Real.exp t * (t - 2) + t + 2) (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) (by fun_prop)
      (fun t _ => (hderiv t).hasDerivWithinAt) ?_
    intro t ht
    exact h1 t (interior_subset ht)
  have hmem0 : (0:ℝ) ∈ Set.Ici 0 := Set.mem_Ici.2 le_rfl
  have hmemy : s ∈ Set.Ici 0 := Set.mem_Ici.2 hs
  have := hmono2 hmem0 hmemy hs
  simpa using this

lemma bennett_ratio_monotoneOn :
    MonotoneOn (fun s : ℝ => (Real.exp s - 1 - s) / s ^ 2) (Set.Ioi 0) := by
  have hcont : ContinuousOn (fun s : ℝ => (Real.exp s - 1 - s) / s ^ 2) (Set.Ioi 0) :=
    (by fun_prop : ContinuousOn (fun s : ℝ => Real.exp s - 1 - s) (Set.Ioi 0)).div
      (by fun_prop : ContinuousOn (fun s : ℝ => s ^ 2) (Set.Ioi 0))
      (by intro x hx; exact pow_ne_zero 2 (ne_of_gt hx))
  refine monotoneOn_of_hasDerivWithinAt_nonneg (D := Set.Ioi 0) (convex_Ioi 0)
    (f := fun s : ℝ => (Real.exp s - 1 - s) / s ^ 2)
    (f' := fun s : ℝ => (Real.exp s * (s - 2) + s + 2) / s ^ 3) hcont ?_ ?_
  · intro t ht
    have ht0 : 0 < t := interior_subset ht
    have hnum : HasDerivAt (fun s : ℝ => Real.exp s - 1 - s) (Real.exp t - 1) t := by
      have h1 : HasDerivAt (fun s : ℝ => Real.exp s) (Real.exp t) t := Real.hasDerivAt_exp t
      have h2 : HasDerivAt (fun s : ℝ => (1:ℝ)) 0 t := hasDerivAt_const t 1
      have h3 : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
      have h4 : HasDerivAt (fun s : ℝ => Real.exp s - 1 - s) (Real.exp t - 0 - 1) t := (h1.sub h2).sub h3
      simpa using h4
    have hden : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
      have h' := hasDerivAt_pow 2 t
      have h2 : (((2:ℕ) : ℝ) * t ^ (2-1)) = 2 * t := by norm_num
      rw [h2] at h'
      exact h'
    have hdiv := hnum.div hden (by positivity : t ^ 2 ≠ 0)
    have hgoal : HasDerivAt (fun s : ℝ => (Real.exp s - 1 - s) / s ^ 2)
        ((Real.exp t * (t - 2) + t + 2) / t ^ 3) t := by
      convert hdiv using 1
      field_simp
      ring
    exact hgoal.hasDerivWithinAt
  · intro t ht
    have ht0 : 0 < t := interior_subset ht
    have hnum := exp_mul_sub_two_add_nonneg ht0.le
    exact div_nonneg hnum (by positivity)

lemma exp_mul_le_quadratic {h d u : ℝ} (hh : 0 < h) (hd : 0 < d) (hu : u ≤ d) :
    Real.exp (h * u) ≤ 1 + h * u + ((Real.exp (h * d) - 1 - h * d) / d ^ 2) * u ^ 2 := by
  set K := (Real.exp (h * d) - 1 - h * d) / d ^ 2 with hK
  by_cases hu0 : u ≤ 0
  · have h1 : Real.exp (h * u) ≤ 1 + h * u + (h * u) ^ 2 / 2 :=
      exp_le_one_add_add_sq_div_two_of_nonpos (by nlinarith)
    have hKge : h ^ 2 / 2 ≤ K := by
      have hq : 1 + (h * d) + (h * d) ^ 2 / 2 ≤ Real.exp (h * d) :=
        Real.quadratic_le_exp_of_nonneg (by positivity)
      rw [hK, le_div_iff₀ (by positivity : (0:ℝ) < d^2)]
      nlinarith
    have hstep : (h ^ 2 / 2) * u ^ 2 ≤ K * u ^ 2 :=
      mul_le_mul_of_nonneg_right hKge (sq_nonneg u)
    have heq : (h * u) ^ 2 / 2 = (h ^ 2 / 2) * u ^ 2 := by ring
    nlinarith
  · have hu0' : 0 < u := lt_of_not_ge hu0
    have hR := bennett_ratio_monotoneOn
      (by positivity : 0 < h * u) (by positivity : 0 < h * d) (by nlinarith)
    have hR' : (Real.exp (h * u) - 1 - h * u) / (h * u) ^ 2 ≤
        (Real.exp (h * d) - 1 - h * d) / (h * d) ^ 2 := hR
    have hAdB : (Real.exp (h * u) - 1 - h * u) * d ^ 2 ≤
        (Real.exp (h * d) - 1 - h * d) * u ^ 2 := by
      rw [show (h*u)^2 = h^2 * u^2 by ring, show (h*d)^2 = h^2 * d^2 by ring] at hR'
      rw [div_le_div_iff₀ (by positivity : (0:ℝ) < h^2 * u^2)
        (by positivity : (0:ℝ) < h^2 * d^2)] at hR'
      have h2 : (0:ℝ) < h^2 := by positivity
      have h3 : h^2 * ((Real.exp (h*u) - 1 - h*u) * d^2) ≤
          h^2 * ((Real.exp (h*d) - 1 - h*d) * u^2) := by nlinarith [hR']
      exact le_of_mul_le_mul_left h3 h2
    have hA : Real.exp (h * u) - 1 - h * u ≤ K * u ^ 2 := by
      rw [hK]
      rw [show ((Real.exp (h*d) - 1 - h*d)/d^2) * u^2 =
        ((Real.exp (h*d) - 1 - h*d) * u^2)/d^2 by ring]
      rw [le_div_iff₀ (by positivity : (0:ℝ) < d^2)]
      exact hAdB
    linarith

lemma lemma2_algebra {b s h : ℝ} (hb : 0 < b) (hs : 0 ≤ s) :
    Real.exp (h * (-(s / b))) * (1 - h * (-(s / b)))
        + ((Real.exp (h * b) - Real.exp (h * (-(s / b))) * (1 + h * (b - (-(s / b)))))
            / (b - (-(s / b))) ^ 2) * (s + (-(s / b)) ^ 2)
      = b ^ 2 / (b ^ 2 + s) * Real.exp (-(s / b) * h) + s / (b ^ 2 + s) * Real.exp (b * h) := by
  have hbs : b ^ 2 + s ≠ 0 := by
    have : 0 < b ^ 2 + s := by nlinarith [sq_nonneg b]
    exact ne_of_gt this
  have hb0 : b ≠ 0 := ne_of_gt hb
  have hd : b - (-(s / b)) = (b ^ 2 + s) / b := by
    field_simp
    ring
  have hE : Real.exp (h * (-(s / b))) = Real.exp (-(s / b) * h) := by
    rw [show h * (-(s / b)) = -(s / b) * h by ring]
  rw [hE, hd]
  field_simp
  ring

theorem lemma2 [IsProbabilityMeasure μ] {X : Ω → ℝ} {b σ2 h : ℝ}
    (hb : 0 < b) (hXm : AEMeasurable X μ) (hX2 : MemLp X 2 μ)
    (hXle : ∀ᵐ ω ∂μ, X ω ≤ b)
    (hmean : μ[X] = 0) (hvar : variance X μ = σ2) (hh : 0 < h) :
    mgf X μ h ≤ b ^ 2 / (b ^ 2 + σ2) * Real.exp (-(σ2 / b) * h)
      + σ2 / (b ^ 2 + σ2) * Real.exp (b * h) := by
  have hσ0 : 0 ≤ σ2 := by rw [← hvar]; exact variance_nonneg X μ
  have hbs : 0 < b ^ 2 + σ2 := by nlinarith [sq_nonneg b]
  set x1 : ℝ := -(σ2 / b) with hx1
  have hd_eq : b - x1 = (b ^ 2 + σ2) / b := by
    rw [hx1]; field_simp; ring
  set d : ℝ := b - x1 with hd
  have hdpos : 0 < d := by rw [hd_eq]; positivity
  set e1 : ℝ := Real.exp (h * x1) with he1
  have he1pos : 0 < e1 := by rw [he1]; positivity
  set C : ℝ := (Real.exp (h * b) - e1 * (1 + h * d)) / d ^ 2 with hC
  have hexp2 : e1 * Real.exp (h * d) = Real.exp (h * b) := by
    rw [he1, ← Real.exp_add]
    congr 1
    rw [hd, hx1]; ring
  
  have hpoint : ∀ᵐ ω ∂μ, Real.exp (h * X ω) ≤ e1 * (1 + h * (X ω - x1)) + C * (X ω - x1) ^ 2 := by
    filter_upwards [hXle] with ω hω
    have hu : X ω - x1 ≤ d := by rw [hd]; linarith
    have hkey := exp_mul_le_quadratic hh hdpos hu
    have hmul := mul_le_mul_of_nonneg_left hkey he1pos.le
    have hexpX : e1 * Real.exp (h * (X ω - x1)) = Real.exp (h * X ω) := by
      rw [he1, ← Real.exp_add]; congr 1; ring
    rw [hexpX] at hmul
    have hCK : e1 * ((Real.exp (h * d) - 1 - h * d) / d ^ 2) = C := by
      rw [hC, ← hexp2]
      field_simp
      ring
    calc Real.exp (h * X ω)
        ≤ e1 * (1 + h * (X ω - x1) + ((Real.exp (h * d) - 1 - h * d) / d ^ 2) * (X ω - x1) ^ 2) :=
          hmul
      _ = e1 * (1 + h * (X ω - x1)) + C * (X ω - x1) ^ 2 := by
          rw [← hCK]; ring
  
  have hXint : Integrable X μ := hX2.integrable (by norm_num)
  have hX2int : Integrable (fun ω => X ω ^ 2) μ := hX2.integrable_sq
  have hsqint : Integrable (fun ω => (X ω - x1) ^ 2) μ := by
    have heq : (fun ω => (X ω - x1) ^ 2) = fun ω => X ω ^ 2 + (-(2 * x1)) * X ω + x1 ^ 2 := by
      funext ω; ring
    rw [heq]
    exact (hX2int.add (hXint.const_mul (-(2 * x1)))).add (integrable_const (x1 ^ 2))
  have hexpint : Integrable (fun ω => Real.exp (h * X ω)) μ := by
    refine Integrable.of_bound ?_ (Real.exp (h * b)) ?_
    · exact Real.continuous_exp.comp_aestronglyMeasurable ((hXm.const_mul h).aestronglyMeasurable)
    filter_upwards [hXle] with ω hω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hquadint : Integrable (fun ω => e1 * (1 + h * (X ω - x1)) + C * (X ω - x1) ^ 2) μ := by
    have h1 : Integrable (fun ω => e1 * (1 + h * (X ω - x1))) μ := by
      have heq : (fun ω => e1 * (1 + h * (X ω - x1)))
          = fun ω => e1 * (1 - h * x1) + (e1 * h) * X ω := by
        funext ω; ring
      rw [heq]
      exact (integrable_const _).add (hXint.const_mul _)
    exact h1.add (hsqint.const_mul C)
  
  have hIntEq : ∫ ω, (e1 * (1 + h * (X ω - x1)) + C * (X ω - x1) ^ 2) ∂μ
      = e1 * (1 - h * x1) + C * (σ2 + x1 ^ 2) := by
    have h1 : ∫ ω, e1 * (1 + h * (X ω - x1)) ∂μ = e1 * (1 - h * x1) := by
      have heq : (fun ω => e1 * (1 + h * (X ω - x1)))
          = fun ω => e1 * ((1 - h * x1) + h * X ω) := by
        funext ω; ring
      rw [heq, integral_const_mul]
      have hinner : ∫ ω, ((1 - h * x1) + h * X ω) ∂μ = (1 - h * x1) := by
        rw [integral_add (integrable_const _) (hXint.const_mul h), integral_const,
          integral_const_mul, hmean]
        simp
      rw [hinner]
    have h2 : ∫ ω, C * (X ω - x1) ^ 2 ∂μ = C * (σ2 + x1 ^ 2) := by
      rw [integral_const_mul]
      congr 1
      have heq : (fun ω => (X ω - x1) ^ 2) = fun ω => X ω ^ 2 + (-(2 * x1)) * X ω + x1 ^ 2 := by
        funext ω; ring
      rw [heq]
      have hstep1 : ∫ ω, (X ω ^ 2 + (-(2 * x1)) * X ω + x1 ^ 2) ∂μ
          = ∫ ω, (X ω ^ 2 + (-(2 * x1)) * X ω) ∂μ + ∫ ω, x1 ^ 2 ∂μ := by
        have h := integral_add (f := fun ω => X ω ^ 2 + (-(2 * x1)) * X ω)
          (g := fun _ => x1 ^ 2) (hX2int.add (hXint.const_mul (-(2 * x1))))
          (integrable_const _)
        simpa using h
      have hstep2 : ∫ ω, (X ω ^ 2 + (-(2 * x1)) * X ω) ∂μ
          = ∫ ω, X ω ^ 2 ∂μ + ∫ ω, (-(2 * x1)) * X ω ∂μ := by
        have h := integral_add (f := fun ω => X ω ^ 2) (g := fun ω => (-(2 * x1)) * X ω)
          hX2int (hXint.const_mul (-(2 * x1)))
        simpa using h
      have hstep3 : ∫ ω, (-(2 * x1)) * X ω ∂μ = (-(2 * x1)) * ∫ ω, X ω ∂μ :=
        integral_const_mul _ _
      have hXsq : ∫ ω, X ω ^ 2 ∂μ = σ2 := by
        rw [← hvar, variance_of_integral_eq_zero hXm hmean]
      rw [hstep1, hstep2, hstep3, hXsq, hmean, integral_const]
      simp
    rw [integral_add]
    · rw [h1, h2]
    · exact (by
        have heq : (fun ω => e1 * (1 + h * (X ω - x1)))
            = fun ω => e1 * (1 - h * x1) + (e1 * h) * X ω := by funext ω; ring
        rw [heq]
        exact (integrable_const _).add (hXint.const_mul _))
    · exact hsqint.const_mul C
  calc mgf X μ h = ∫ ω, Real.exp (h * X ω) ∂μ := rfl
    _ ≤ ∫ ω, (e1 * (1 + h * (X ω - x1)) + C * (X ω - x1) ^ 2) ∂μ :=
        integral_mono_ae hexpint hquadint hpoint
    _ = e1 * (1 - h * x1) + C * (σ2 + x1 ^ 2) := hIntEq
    _ = b ^ 2 / (b ^ 2 + σ2) * Real.exp (-(σ2 / b) * h) + σ2 / (b ^ 2 + σ2) * Real.exp (b * h) := by
        rw [he1, hx1, hC, hd]
        exact lemma2_algebra hb hσ0

noncomputable def f3arg (c u : ℝ) : ℝ :=
  1 / (1 + u) * Real.exp (-c * u) + u / (1 + u) * Real.exp c

noncomputable def f3 (c u : ℝ) : ℝ := Real.log (f3arg c u)

noncomputable def f3g (c y : ℝ) : ℝ := y⁻¹ * Real.exp (-(c * y)) - y⁻¹ + 1

noncomputable def f3g' (c y : ℝ) : ℝ :=
  ((-(y ^ 2)⁻¹) - c * y⁻¹) * Real.exp (-(c * y)) + (y ^ 2)⁻¹

noncomputable def f3g'' (c y : ℝ) : ℝ :=
  (2 * (y ^ 3)⁻¹ + 2 * c * (y ^ 2)⁻¹ + c ^ 2 * y⁻¹) * Real.exp (-(c * y)) - 2 * (y ^ 3)⁻¹

lemma f3g_pos {c y : ℝ} (hc : 0 < c) (hy : 1 ≤ y) : 0 < f3g c y := by
  rcases lt_or_eq_of_le hy with hlt | heq
  · have hy0 : 0 < y := by linarith
    have hexp : Real.exp (-(c * y)) < 1 := by
      have h : -(c * y) < 0 := by nlinarith
      calc Real.exp (-(c * y)) < Real.exp 0 := Real.exp_lt_exp.mpr h
        _ = 1 := Real.exp_zero
    have hrew : f3g c y = 1 - y⁻¹ * (1 - Real.exp (-(c * y))) := by
      rw [f3g]; ring
    rw [hrew]
    have hyinv : y⁻¹ < 1 := by
      rw [inv_eq_one_div, div_lt_one hy0]
      exact hlt
    have hexppos : 0 < Real.exp (-(c * y)) := Real.exp_pos _
    have hpos2 : 0 < 1 - Real.exp (-(c * y)) := by linarith
    have h2 : 1 - Real.exp (-(c * y)) < 1 := by linarith
    have hprod : y⁻¹ * (1 - Real.exp (-(c * y))) < 1 := by
      have h := mul_lt_mul'' hyinv h2 (le_of_lt (inv_pos.mpr hy0)) (le_of_lt hpos2)
      simpa using h
    linarith
  · subst heq
    rw [f3g]
    have hval : 1⁻¹ * Real.exp (-(c * 1)) - 1⁻¹ + 1 = Real.exp (-(c * 1)) := by ring
    rw [hval]
    exact Real.exp_pos _

lemma hasDerivAt_exp_neg {c y : ℝ} :
    HasDerivAt (fun y : ℝ => Real.exp (-(c * y))) (-c * Real.exp (-(c * y))) y := by
  have hinner : HasDerivAt (fun y : ℝ => -(c * y)) (-c) y := by
    have h := (hasDerivAt_id y).const_mul c
    have h' : HasDerivAt (fun y : ℝ => -(c * y)) (-(c * 1)) y := h.neg
    simpa using h'
  have houter : HasDerivAt (Real.exp ∘ fun y : ℝ => -(c * y)) (Real.exp (-(c * y)) * -c) y :=
    (Real.hasDerivAt_exp (-(c * y))).comp y hinner
  convert houter using 1
  · funext x; simp [Function.comp_apply]
  · ring

lemma hasDerivAt_f3g {c y : ℝ} (hy : y ≠ 0) :
    HasDerivAt (f3g c) (f3g' c y) y := by
  have hinv : HasDerivAt (fun y : ℝ => y⁻¹) (-(y ^ 2)⁻¹) y := hasDerivAt_inv hy
  have hexp := hasDerivAt_exp_neg (c := c) (y := y)
  have hprod := hinv.mul hexp
  have hneg : HasDerivAt (fun y : ℝ => -y⁻¹) ((y ^ 2)⁻¹) y := by
    have h := hinv.neg
    have h2 : (- -(y ^ 2)⁻¹ : ℝ) = (y ^ 2)⁻¹ := by ring
    rw [h2] at h
    exact h
  have h' : HasDerivAt (fun y : ℝ => y⁻¹ * Real.exp (-(c * y)) + -y⁻¹ + 1)
      ((-(y ^ 2)⁻¹) * Real.exp (-(c * y)) + y⁻¹ * (-c * Real.exp (-(c * y))) + (y ^ 2)⁻¹) y := by
    have h3 := (hprod.add hneg).add_const 1
    simpa [Pi.add_apply] using h3
  change HasDerivAt (fun y : ℝ => y⁻¹ * Real.exp (-(c * y)) - y⁻¹ + 1)
    (((-(y ^ 2)⁻¹) - c * y⁻¹) * Real.exp (-(c * y)) + (y ^ 2)⁻¹) y
  convert h' using 1
  ring

lemma hasDerivAt_f3g' {c y : ℝ} (hy : y ≠ 0) :
    HasDerivAt (f3g' c) (f3g'' c y) y := by
  have hsq : HasDerivAt (fun y : ℝ => (y ^ 2)⁻¹) (-2 * (y ^ 3)⁻¹) y := by
    have hbase : HasDerivAt (fun y : ℝ => y ^ 2) (2 * y) y := by
      have h := hasDerivAt_pow 2 y
      have h2 : (((2 : ℕ) : ℝ) * y ^ (2 - 1)) = 2 * y := by norm_num
      rw [h2] at h
      exact h
    have h := hbase.inv (pow_ne_zero 2 hy)
    convert h using 1
    field_simp
  have hneg : HasDerivAt (fun y : ℝ => -(y ^ 2)⁻¹) (2 * (y ^ 3)⁻¹) y := by
    have h := hsq.const_mul (-1 : ℝ)
    convert h using 1
    · funext x; ring
    · ring
  have hinv : HasDerivAt (fun y : ℝ => y⁻¹) (-(y ^ 2)⁻¹) y := hasDerivAt_inv hy
  have hcm : HasDerivAt (fun y : ℝ => c * y⁻¹) (c * (-(y ^ 2)⁻¹)) y := hinv.const_mul c
  have hA : HasDerivAt (fun y : ℝ => -(y ^ 2)⁻¹ - c * y⁻¹)
      (2 * (y ^ 3)⁻¹ - c * (-(y ^ 2)⁻¹)) y := hneg.sub hcm
  have hexp := hasDerivAt_exp_neg (c := c) (y := y)
  have hprod := hA.mul hexp
  have h' : HasDerivAt
      (fun y : ℝ => (-(y ^ 2)⁻¹ - c * y⁻¹) * Real.exp (-(c * y)) + (y ^ 2)⁻¹)
      ((2 * (y ^ 3)⁻¹ - c * (-(y ^ 2)⁻¹)) * Real.exp (-(c * y))
        + (-(y ^ 2)⁻¹ - c * y⁻¹) * (-c * Real.exp (-(c * y))) + (-2 * (y ^ 3)⁻¹)) y := by
    have h3 := hprod.add hsq
    convert h3 using 1
  change HasDerivAt (fun y : ℝ => (-(y ^ 2)⁻¹ - c * y⁻¹) * Real.exp (-(c * y)) + (y ^ 2)⁻¹)
    ((2 * (y ^ 3)⁻¹ + 2 * c * (y ^ 2)⁻¹ + c ^ 2 * y⁻¹) * Real.exp (-(c * y)) - 2 * (y ^ 3)⁻¹) y
  convert h' using 1
  ring

lemma f3g''_neg {c y : ℝ} (hc : 0 < c) (hy : 0 < y) : f3g'' c y < 0 := by
  have hcy : 0 < c * y := mul_pos hc hy
  have hTaylor : 1 + c * y + (c * y) ^ 2 / 2 < Real.exp (c * y) := by
    have hsum := Real.sum_le_exp_of_nonneg hcy.le 4
    have hsplit : ∑ i ∈ Finset.range 4, (c * y) ^ i / ((i.factorial : ℕ) : ℝ)
        = 1 + c * y + (c * y) ^ 2 / 2 + (c * y) ^ 3 / 6 := by
      simp [Finset.sum_range_succ]
      norm_num
    rw [hsplit] at hsum
    have hpos : 0 < (c * y) ^ 3 / 6 := by positivity
    linarith
  have hexpinv : Real.exp (-(c * y)) = (Real.exp (c * y))⁻¹ := Real.exp_neg (c * y)
  have hmul : f3g'' c y * (y ^ 3 * Real.exp (c * y))
      = 2 + 2 * (c * y) + (c * y) ^ 2 - 2 * Real.exp (c * y) := by
    rw [f3g'', hexpinv]
    field_simp
  have hlt : f3g'' c y * (y ^ 3 * Real.exp (c * y)) < 0 := by
    rw [hmul]
    nlinarith
  have hposfac : 0 < y ^ 3 * Real.exp (c * y) := by positivity
  exact lt_of_mul_lt_mul_right (by simpa using hlt) hposfac.le

lemma f3_arg_eq {c u : ℝ} (hu : 0 < 1 + u) :
    f3arg c u = Real.exp c * f3g c (1 + u) := by
  rw [f3arg, f3g]
  have hexpid : Real.exp (-c * u) = Real.exp c * Real.exp (-(c * (1 + u))) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexpid]
  field_simp
  ring

lemma f3_eq {c u : ℝ} (hc : 0 < c) (hu : 0 ≤ u) :
    f3 c u = Real.log (f3g c (1 + u)) + c := by
  have h1u : 0 < 1 + u := by linarith
  have hpos : 0 < f3g c (1 + u) := f3g_pos hc (by linarith)
  have harg : f3arg c u = Real.exp c * f3g c (1 + u) := f3_arg_eq h1u
  rw [f3, harg, Real.log_mul (Real.exp_ne_zero c) (ne_of_gt hpos), Real.log_exp]
  ring

lemma hasDerivAt_f3 {c u : ℝ} (hc : 0 < c) (hu : 0 < u) :
    HasDerivAt (f3 c) (f3g' c (1 + u) / f3g c (1 + u)) u := by
  have hy : (1 + u) ≠ 0 := by linarith
  have hpos : 0 < f3g c (1 + u) := f3g_pos hc (by linarith)
  have hinner : HasDerivAt (fun v : ℝ => 1 + v) 1 u := by
    simpa using (hasDerivAt_id u).const_add (1 : ℝ)
  have hcomp : HasDerivAt (fun v : ℝ => f3g c (1 + v)) (f3g' c (1 + u)) u := by
    have h := (hasDerivAt_f3g (c := c) (y := 1 + u) hy).comp u hinner
    convert h using 1
    · funext x; simp [Function.comp_apply]
    · ring
  have hlog : HasDerivAt (fun v : ℝ => Real.log (f3g c (1 + v)))
      (f3g' c (1 + u) / f3g c (1 + u)) u :=
    hcomp.log (ne_of_gt hpos)
  have hfin : HasDerivAt (fun v : ℝ => Real.log (f3g c (1 + v)) + c)
      (f3g' c (1 + u) / f3g c (1 + u)) u := hlog.add_const c
  have hev : f3 c =ᶠ[nhds u] fun v => Real.log (f3g c (1 + v)) + c := by
    filter_upwards [isOpen_Ioi.mem_nhds hu] with v hv
    exact f3_eq hc (le_of_lt hv)
  exact hfin.congr_of_eventuallyEq hev

lemma hasDerivAt_f3deriv {c u : ℝ} (hc : 0 < c) (hu : 0 < u) :
    HasDerivAt (fun v : ℝ => f3g' c (1 + v) / f3g c (1 + v))
      ((f3g'' c (1 + u) * f3g c (1 + u) - (f3g' c (1 + u)) ^ 2)
        / (f3g c (1 + u)) ^ 2) u := by
  have hy : (1 + u) ≠ 0 := by linarith
  have hpos : 0 < f3g c (1 + u) := f3g_pos hc (by linarith)
  have hinner : HasDerivAt (fun v : ℝ => 1 + v) 1 u := by
    simpa using (hasDerivAt_id u).const_add (1 : ℝ)
  have h1 : HasDerivAt (fun v : ℝ => f3g' c (1 + v)) (f3g'' c (1 + u)) u := by
    have h := (hasDerivAt_f3g' (c := c) (y := 1 + u) hy).comp u hinner
    convert h using 1
    · funext x; simp [Function.comp_apply]
    · ring
  have h2 : HasDerivAt (fun v : ℝ => f3g c (1 + v)) (f3g' c (1 + u)) u := by
    have h := (hasDerivAt_f3g (c := c) (y := 1 + u) hy).comp u hinner
    convert h using 1
    · funext x; simp [Function.comp_apply]
    · ring
  have hdiv := h1.div h2 (ne_of_gt hpos)
  convert hdiv using 1
  ring

theorem f3_second_deriv_neg {c u : ℝ} (hc : 0 < c) (hu : 0 < u) :
    deriv (deriv (f3 c)) u < 0 := by
  have hev : deriv (f3 c) =ᶠ[nhds u] fun v => f3g' c (1 + v) / f3g c (1 + v) := by
    filter_upwards [isOpen_Ioi.mem_nhds hu] with v hv
    exact (hasDerivAt_f3 hc hv).deriv
  rw [hev.deriv_eq, (hasDerivAt_f3deriv hc hu).deriv]
  have hpos : 0 < f3g c (1 + u) := f3g_pos hc (by linarith)
  have hneg : f3g'' c (1 + u) < 0 := f3g''_neg hc (by linarith)
  have hg' : f3g'' c (1 + u) * f3g c (1 + u) < 0 := mul_neg_of_neg_of_pos hneg hpos
  have hnum : f3g'' c (1 + u) * f3g c (1 + u) - (f3g' c (1 + u)) ^ 2 < 0 := by
    have := sq_nonneg (f3g' c (1 + u))
    linarith
  exact div_neg_of_neg_of_pos hnum (by positivity)

lemma f3_continuousOn {c : ℝ} (hc : 0 < c) : ContinuousOn (f3 c) (Set.Ici 0) := by
  have hinv : ContinuousOn (fun u : ℝ => (1 + u)⁻¹) (Set.Ici 0) :=
    (by fun_prop : ContinuousOn (fun u : ℝ => 1 + u) (Set.Ici 0)).inv₀ (fun u hu => by
      have h : (0:ℝ) ≤ u := hu
      positivity)
  have hexp1 : ContinuousOn (fun u : ℝ => Real.exp (-c * u)) (Set.Ici 0) := by fun_prop
  have h1 : ContinuousOn (fun u : ℝ => 1 / (1 + u) * Real.exp (-c * u)) (Set.Ici 0) := by
    have hrew : (fun u : ℝ => 1 / (1 + u) * Real.exp (-c * u))
        = fun u => (1 + u)⁻¹ * Real.exp (-c * u) := by
      funext u; rw [one_div]
    rw [hrew]
    exact hinv.mul hexp1
  have h2 : ContinuousOn (fun u : ℝ => u / (1 + u) * Real.exp c) (Set.Ici 0) := by
    have hrew : (fun u : ℝ => u / (1 + u) * Real.exp c)
        = fun u => u * (1 + u)⁻¹ * Real.exp c := by
      funext u; rw [div_eq_mul_inv]
    rw [hrew]
    exact (continuous_id.continuousOn.mul hinv).mul continuous_const.continuousOn
  have hG : ContinuousOn (f3arg c) (Set.Ici 0) := h1.add h2
  have hne : ∀ u ∈ Set.Ici (0:ℝ), f3arg c u ≠ 0 := by
    intro u hu
    have hu0 : (0:ℝ) ≤ u := hu
    have h1u : 0 < 1 + u := by linarith
    have harg : f3arg c u = Real.exp c * f3g c (1 + u) := f3_arg_eq h1u
    rw [harg]
    exact ne_of_gt (mul_pos (Real.exp_pos c) (f3g_pos hc (by linarith)))
  exact hG.log hne

theorem f3_concaveOn {c : ℝ} (hc : 0 < c) : ConcaveOn ℝ (Set.Ici 0) (f3 c) := by
  refine concaveOn_of_hasDerivWithinAt2_nonpos (D := Set.Ici (0:ℝ)) (f := f3 c)
    (f' := fun v => f3g' c (1 + v) / f3g c (1 + v))
    (f'' := fun v => (f3g'' c (1 + v) * f3g c (1 + v) - (f3g' c (1 + v)) ^ 2)
      / (f3g c (1 + v)) ^ 2)
    (convex_Ici 0) (f3_continuousOn hc) ?_ ?_ ?_
  · intro x hx
    have hx' : 0 < x := by rwa [interior_Ici] at hx
    exact (hasDerivAt_f3 hc hx').hasDerivWithinAt
  · intro x hx
    have hx' : 0 < x := by rwa [interior_Ici] at hx
    exact (hasDerivAt_f3deriv hc hx').hasDerivWithinAt
  · intro x hx
    have hx' : 0 < x := by rwa [interior_Ici] at hx
    have h1x : 0 < 1 + x := by linarith
    have hpos : 0 < f3g c (1 + x) := f3g_pos hc (by linarith)
    have hneg : f3g'' c (1 + x) < 0 := f3g''_neg hc h1x
    have hg' : f3g'' c (1 + x) * f3g c (1 + x) < 0 := mul_neg_of_neg_of_pos hneg hpos
    have hnum : f3g'' c (1 + x) * f3g c (1 + x) - (f3g' c (1 + x)) ^ 2 < 0 := by
      have := sq_nonneg (f3g' c (1 + x))
      linarith
    exact le_of_lt (div_neg_of_neg_of_pos hnum (by positivity))

end Hoeffding

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Hoeffding

noncomputable section

def twoPointVar (b s2 : ℝ) (ω : Bool) : ℝ := if ω then b else -(s2 / b)

def twoPointMeasure (b s2 : ℝ) : Measure Bool :=
  ENNReal.ofReal (b ^ 2 / (b ^ 2 + s2)) • Measure.dirac false +
    ENNReal.ofReal (s2 / (b ^ 2 + s2)) • Measure.dirac true

lemma twoPointMeasure_isProbability {b s2 : ℝ} (hb : 0 < b) (hs2 : 0 < s2) :
    IsProbabilityMeasure (twoPointMeasure b s2) := by
  have hd : b ^ 2 + s2 ≠ 0 := by positivity
  have h1 : (0:ℝ) ≤ b ^ 2 / (b ^ 2 + s2) := by positivity
  have h2 : (0:ℝ) ≤ s2 / (b ^ 2 + s2) := by positivity
  refine ⟨?_⟩
  unfold twoPointMeasure
  rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply]
  rw [Measure.dirac_apply_of_mem (Set.mem_univ _), Measure.dirac_apply_of_mem (Set.mem_univ _)]
  rw [smul_eq_mul, smul_eq_mul, mul_one, mul_one]
  rw [← ENNReal.ofReal_add h1 h2]
  rw [show b ^ 2 / (b ^ 2 + s2) + s2 / (b ^ 2 + s2) = 1 by field_simp]
  simp

lemma integral_twoPoint {b s2 : ℝ} (hb : 0 < b) (hs2 : 0 < s2) (f : Bool → ℝ) :
    ∫ ω, f ω ∂(twoPointMeasure b s2)
      = b ^ 2 / (b ^ 2 + s2) * f false + s2 / (b ^ 2 + s2) * f true := by
  have h1 : (0:ℝ) ≤ b ^ 2 / (b ^ 2 + s2) := by positivity
  have h2 : (0:ℝ) ≤ s2 / (b ^ 2 + s2) := by positivity
  have hcf : ENNReal.ofReal (b ^ 2 / (b ^ 2 + s2)) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hct : ENNReal.ofReal (s2 / (b ^ 2 + s2)) ≠ ⊤ := ENNReal.ofReal_ne_top
  unfold twoPointMeasure
  rw [integral_add_measure]
  · rw [integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    rw [ENNReal.toReal_ofReal h1, ENNReal.toReal_ofReal h2]
    rw [smul_eq_mul, smul_eq_mul]
  · exact Integrable.smul_measure (integrable_dirac (by simp)) hcf
  · exact Integrable.smul_measure (integrable_dirac (by simp)) hct

theorem twoPoint_mean {b s2 : ℝ} (hb : 0 < b) (hs2 : 0 < s2) :
    ∫ ω, twoPointVar b s2 ω ∂(twoPointMeasure b s2) = 0 := by
  rw [integral_twoPoint hb hs2]
  unfold twoPointVar
  simp only [Bool.false_eq_true, if_false, if_true]
  have hd : b ^ 2 + s2 ≠ 0 := by positivity
  field_simp
  ring

theorem twoPoint_second_moment {b s2 : ℝ} (hb : 0 < b) (hs2 : 0 < s2) :
    ∫ ω, (twoPointVar b s2 ω) ^ 2 ∂(twoPointMeasure b s2) = s2 := by
  rw [integral_twoPoint hb hs2]
  unfold twoPointVar
  simp only [Bool.false_eq_true, if_false, if_true]
  have hd : b ^ 2 + s2 ≠ 0 := by positivity
  have hb0 : b ≠ 0 := ne_of_gt hb
  field_simp
  ring

theorem twoPoint_variance {b s2 : ℝ} (hb : 0 < b) (hs2 : 0 < s2) :
    variance (twoPointVar b s2) (twoPointMeasure b s2) = s2 := by
  haveI := twoPointMeasure_isProbability hb hs2
  rw [variance_eq_integral (measurable_of_finite _).aemeasurable]
  rw [show ∫ ω, (twoPointVar b s2 ω - ∫ x, twoPointVar b s2 x ∂(twoPointMeasure b s2)) ^ 2
        ∂(twoPointMeasure b s2) = ∫ ω, (twoPointVar b s2 ω) ^ 2 ∂(twoPointMeasure b s2) by
      rw [twoPoint_mean hb hs2]; simp]
  exact twoPoint_second_moment hb hs2

theorem twoPoint_mgf {b s2 h : ℝ} (hb : 0 < b) (hs2 : 0 < s2) :
    mgf (twoPointVar b s2) (twoPointMeasure b s2) h =
      b ^ 2 / (b ^ 2 + s2) * Real.exp (-(s2 / b) * h) +
        s2 / (b ^ 2 + s2) * Real.exp (b * h) := by
  rw [mgf]
  have hf : (fun ω => Real.exp (h * twoPointVar b s2 ω))
      = fun ω => if ω then Real.exp (h * b) else Real.exp (h * (-(s2 / b))) := by
    funext ω
    unfold twoPointVar
    by_cases hω : ω
    · simp [hω]
    · simp [hω]
  rw [hf, integral_twoPoint hb hs2]
  simp only [Bool.false_eq_true, if_false, if_true]
  congr 1
  · congr 1; ring
  · congr 1; ring

theorem lemma2_bound_attained {b s2 h : ℝ} (hb : 0 < b) (hs2 : 0 < s2)
    (hh : 0 < h) :
    mgf (twoPointVar b s2) (twoPointMeasure b s2) h =
      b ^ 2 / (b ^ 2 + s2) * Real.exp (-(s2 / b) * h) +
        s2 / (b ^ 2 + s2) * Real.exp (b * h) :=
  twoPoint_mgf hb hs2

end

end Hoeffding

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Hoeffding

noncomputable section

def gfun (m : ℝ) : ℝ :=
  if m < 1 / 2 then Real.log ((1 - m) / m) / (1 - 2 * m)
  else 1 / (2 * m * (1 - m))

def klDiv (m t : ℝ) : ℝ :=
  (m + t) * Real.log ((m + t) / m) + (1 - m - t) * Real.log ((1 - m - t) / (1 - m))

def Gfun (m t : ℝ) : ℝ := klDiv m t / t ^ 2

def Hfun (x : ℝ) : ℝ := (1 - 2 / x) * Real.log (1 - x)

theorem hasDerivAt_klDiv {m t : ℝ} (hm0 : 0 < m) (hm1 : m < 1) (ht0 : 0 < t)
    (ht1 : t < 1 - m) :
    HasDerivAt (fun s => klDiv m s)
      (Real.log ((m + t) / m) - Real.log ((1 - m - t) / (1 - m))) t := by
  have hmt : 0 < m + t := by linarith
  have h1mt : 0 < 1 - m - t := by linarith
  have hmne : m ≠ 0 := ne_of_gt hm0
  have h1m : (1 : ℝ) - m ≠ 0 := by linarith
  
  have h1 : HasDerivAt (fun s : ℝ => (m + s) * Real.log ((m + s) / m))
      (Real.log ((m + t) / m) + 1) t := by
    have hu : HasDerivAt (fun s : ℝ => m + s) 1 t := by
      simpa using (hasDerivAt_id t).const_add m
    have hv : HasDerivAt (fun s : ℝ => (m + s) / m) (1 / m) t := by
      simpa using hu.div_const m
    have hvne : (m + t) / m ≠ 0 := by positivity
    have hlog : HasDerivAt (fun s : ℝ => Real.log ((m + s) / m)) (1 / (m + t)) t := by
      have h := hv.log hvne
      convert h using 1
      field_simp
    have h := hu.mul hlog
    have hval : 1 * Real.log ((m + t) / m) + (m + t) * (1 / (m + t))
        = Real.log ((m + t) / m) + 1 := by
      field_simp
    rw [hval] at h
    exact h
  
  have h2 : HasDerivAt (fun s : ℝ => (1 - m - s) * Real.log ((1 - m - s) / (1 - m)))
      (-Real.log ((1 - m - t) / (1 - m)) - 1) t := by
    have hu : HasDerivAt (fun s : ℝ => 1 - m - s) (-1) t := by
      have h : HasDerivAt (fun s : ℝ => (1 - m) - s) (0 - 1) t :=
        (hasDerivAt_const t (1 - m : ℝ)).sub (hasDerivAt_id t)
      simpa using h
    have hv : HasDerivAt (fun s : ℝ => (1 - m - s) / (1 - m)) (-1 / (1 - m)) t := by
      simpa using hu.div_const (1 - m)
    have hvne : (1 - m - t) / (1 - m) ≠ 0 := by positivity
    have hlog : HasDerivAt (fun s : ℝ => Real.log ((1 - m - s) / (1 - m)))
        (-1 / (1 - m - t)) t := by
      have h := hv.log hvne
      convert h using 1
      field_simp
    have h := hu.mul hlog
    have hval : -1 * Real.log ((1 - m - t) / (1 - m)) + (1 - m - t) * (-1 / (1 - m - t))
        = -Real.log ((1 - m - t) / (1 - m)) - 1 := by
      field_simp
      ring
    rw [hval] at h
    exact h
  have hsum := h1.add h2
  have hfun : (fun s => klDiv m s)
      = fun s => (m + s) * Real.log ((m + s) / m) +
          (1 - m - s) * Real.log ((1 - m - s) / (1 - m)) := by
    rfl
  rw [hfun]
  convert hsum using 1
  ring

theorem hasDerivAt_Hfun {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt Hfun (2 * Real.log (1 - x) / x ^ 2 - (1 - 2 / x) / (1 - x)) x := by
  have h1mx : 0 < 1 - x := by linarith
  have hxne : x ≠ 0 := ne_of_gt hx0
  have h1mxne : (1 : ℝ) - x ≠ 0 := ne_of_gt h1mx
  
  have hf : HasDerivAt (fun y : ℝ => 1 - 2 / y) (2 / x ^ 2) x := by
    have hinv : HasDerivAt (fun y : ℝ => y⁻¹) (-(x ^ 2)⁻¹) x := hasDerivAt_inv hxne
    have h2 : HasDerivAt (fun y : ℝ => 2 / y) (2 * (-(x ^ 2)⁻¹)) x := by
      have h := hinv.const_mul (2 : ℝ)
      simpa [div_eq_mul_inv] using h
    have h := h2.const_sub (1 : ℝ)
    have hval : -(2 * (-(x ^ 2)⁻¹)) = 2 / x ^ 2 := by
      field_simp
    rw [hval] at h
    exact h
  
  have hg : HasDerivAt (fun y : ℝ => Real.log (1 - y)) (-1 / (1 - x)) x := by
    have hi : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
      have h := (hasDerivAt_id x).const_sub (1 : ℝ)
      simpa using h
    exact hi.log h1mxne
  have h := hf.mul hg
  unfold Hfun
  convert h using 1
  field_simp
  ring

theorem hasDerivAt_Gfun {m t : ℝ} (hm0 : 0 < m) (hm1 : m < 1) (ht0 : 0 < t)
    (ht1 : t < 1 - m) :
    HasDerivAt (Gfun m) ((Hfun (t / (1 - m)) - Hfun (t / (m + t))) / t ^ 2) t := by
  have hmt : 0 < m + t := by linarith
  have h1mt : 0 < 1 - m - t := by linarith
  have hmne : m ≠ 0 := ne_of_gt hm0
  have h1m : 0 < 1 - m := by linarith
  have htne : t ≠ 0 := ne_of_gt ht0
  have hD := hasDerivAt_klDiv hm0 hm1 ht0 ht1
  have ht2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
    simpa using hasDerivAt_pow 2 t
  have hG : HasDerivAt (fun s => klDiv m s / s ^ 2)
      (((Real.log ((m + t) / m) - Real.log ((1 - m - t) / (1 - m))) * t ^ 2
        - klDiv m t * (2 * t)) / (t ^ 2) ^ 2) t :=
    hD.div ht2 (by positivity)
  
  have hval : ((Real.log ((m + t) / m) - Real.log ((1 - m - t) / (1 - m))) * t ^ 2
        - klDiv m t * (2 * t)) / (t ^ 2) ^ 2
      = (Hfun (t / (1 - m)) - Hfun (t / (m + t))) / t ^ 2 := by
    have h1eq : 1 - t / (1 - m) = (1 - m - t) / (1 - m) := by
      field_simp
    have h2eq : 1 - t / (m + t) = m / (m + t) := by
      field_simp
      ring
    have hlog1 : Real.log (1 - t / (1 - m)) = Real.log ((1 - m - t) / (1 - m)) := by
      rw [h1eq]
    have hlog2 : Real.log (1 - t / (m + t)) = -Real.log ((m + t) / m) := by
      rw [h2eq, Real.log_div hmne (ne_of_gt hmt),
        Real.log_div (ne_of_gt hmt) hmne]
      ring
    have hA : t / (1 - m) ≠ 0 := by positivity
    have hB : t / (m + t) ≠ 0 := by positivity
    have hC : 1 - t / (1 - m) ≠ 0 := by
      rw [h1eq]; positivity
    have hD' : 1 - t / (m + t) ≠ 0 := by
      rw [h2eq]; positivity
    unfold Hfun klDiv
    rw [hlog1, hlog2]
    field_simp
    ring
  rw [show (fun s => klDiv m s / s ^ 2) = Gfun m from rfl, hval] at hG
  exact hG

lemma phi_nonneg {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    0 ≤ 2 * Real.log s - s + s⁻¹ := by
  have hsne : s ≠ 0 := ne_of_gt hs0
  have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun y : ℝ => 2 * Real.log y - y + y⁻¹) (2 / x - 1 - 1 / x ^ 2) x := by
    intro x hx
    have hx0 : 0 < x := hx
    have hlog : HasDerivAt (fun y : ℝ => 2 * Real.log y) (2 * x⁻¹) x :=
      (Real.hasDerivAt_log (ne_of_gt hx0)).const_mul 2
    have hinv : HasDerivAt (fun y : ℝ => y⁻¹) (-(x ^ 2)⁻¹) x := hasDerivAt_inv (ne_of_gt hx0)
    have h := (hlog.sub (hasDerivAt_id x)).add hinv
    have hval : 2 * x⁻¹ - 1 + -(x ^ 2)⁻¹ = 2 / x - 1 - 1 / x ^ 2 := by
      field_simp
      ring
    rw [hval] at h
    exact h
  have hanti : AntitoneOn (fun y : ℝ => 2 * Real.log y - y + y⁻¹) (Set.Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    · 
      have hlog : ContinuousOn Real.log (Set.Ioi 0) :=
        Real.continuousOn_log.mono (fun x hx => ne_of_gt hx)
      have hinv : ContinuousOn (fun y : ℝ => y⁻¹) (Set.Ioi 0) :=
        ContinuousOn.inv₀ continuousOn_id (fun x hx => ne_of_gt hx)
      exact ((continuousOn_const.mul hlog).sub continuousOn_id).add hinv
    · 
      intro x hx
      rw [interior_Ioi] at hx
      exact (hderiv x hx).differentiableAt.differentiableWithinAt
    · 
      intro x hx
      rw [interior_Ioi] at hx
      rw [(hderiv x hx).deriv]
      have hx0 : 0 < x := hx
      have hval : 2 / x - 1 - 1 / x ^ 2 = -((x - 1) ^ 2) / x ^ 2 := by
        field_simp
        ring
      rw [hval]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (sq_nonneg _)
  have hmem : s ∈ Set.Ioi (0 : ℝ) := hs0
  have h1m : (1 : ℝ) ∈ Set.Ioi (0 : ℝ) := by simp
  have hle := hanti hmem h1m (by simpa using hs1)
  have h1 : (fun y : ℝ => 2 * Real.log y - y + y⁻¹) 1 = 0 := by simp
  linarith

lemma Hfun_deriv_nonneg {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : 0 ≤ deriv Hfun x := by
  have h := hasDerivAt_Hfun hx0 hx1
  rw [h.deriv]
  have h1x : 0 < 1 - x := by linarith
  have hkey : 2 * Real.log (1 - x) / x ^ 2 - (1 - 2 / x) / (1 - x)
      = (2 * (1 - x) * Real.log (1 - x) - (x ^ 2 - 2 * x)) / (x ^ 2 * (1 - x)) := by
    field_simp
  rw [hkey]
  apply div_nonneg _ (mul_pos (pow_pos hx0 2) h1x).le
  have hphi := phi_nonneg (s := 1 - x) h1x (by linarith)
  have hnum : 2 * (1 - x) * Real.log (1 - x) - (x ^ 2 - 2 * x)
      = (1 - x) * (2 * Real.log (1 - x) - (1 - x) + (1 - x)⁻¹) := by
    field_simp
    ring
  rw [hnum]
  exact mul_nonneg (le_of_lt h1x) hphi

theorem Hfun_monotoneOn : MonotoneOn Hfun (Set.Ioo 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioo 0 1)
  · 
    unfold Hfun
    apply ContinuousOn.mul
    · apply ContinuousOn.sub continuous_const.continuousOn
      exact ContinuousOn.div continuous_const.continuousOn continuousOn_id
        (fun x hx => ne_of_gt hx.1)
    · apply ContinuousOn.log
      · exact continuous_const.continuousOn.sub continuousOn_id
      · intro x hx; linarith [hx.2]
  · 
    intro x hx
    rw [interior_Ioo] at hx
    exact (hasDerivAt_Hfun hx.1 hx.2).differentiableAt.differentiableWithinAt
  · 
    intro x hx
    rw [interior_Ioo] at hx
    exact Hfun_deriv_nonneg hx.1 hx.2

lemma Gfun_continuousOn_Icc {m t s : ℝ} (hm0 : 0 < m) (ht0 : 0 < t) (hs : s < 1 - m) :
    ContinuousOn (Gfun m) (Set.Icc t s) := by
  unfold Gfun klDiv
  apply ContinuousOn.div
  · apply ContinuousOn.add
    · apply ContinuousOn.mul
      · exact (continuous_const.continuousOn.add continuous_id.continuousOn)
      · apply ContinuousOn.log
        · exact ContinuousOn.div_const
            (continuous_const.continuousOn.add continuous_id.continuousOn) m
        · intro x hx
          have hx0 : 0 < x := lt_of_lt_of_le ht0 hx.1
          have h1 : 0 < m + x := by linarith
          positivity
    · apply ContinuousOn.mul
      · exact continuous_const.continuousOn.sub continuous_id.continuousOn
      · apply ContinuousOn.log
        · exact ContinuousOn.div_const
            (continuous_const.continuousOn.sub continuous_id.continuousOn) (1 - m)
        · intro x hx
          have hx1 : x ≤ s := hx.2
          have h1 : 0 < 1 - m - x := by linarith
          have h1m : 0 < 1 - m := lt_trans (lt_of_lt_of_le (lt_of_lt_of_le ht0 hx.1) hx.2) hs
          positivity
  · exact continuous_id.continuousOn.pow 2
  · intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le ht0 hx.1
    positivity

lemma deriv_Gfun_nonpos {m t : ℝ} (hm0 : 0 < m) (hm1 : m < 1) (ht0 : 0 < t)
    (ht1 : t < 1 - m) (h : t ≤ 1 - 2 * m) : deriv (Gfun m) t ≤ 0 := by
  have h' := hasDerivAt_Gfun hm0 hm1 ht0 ht1
  rw [h'.deriv]
  have hden : 0 < t ^ 2 := by positivity
  apply div_nonpos_of_nonpos_of_nonneg _ (le_of_lt hden)
  have h1m : 0 < 1 - m := by linarith
  have hmt : 0 < m + t := by linarith
  have hx : t / (1 - m) ∈ Set.Ioo (0:ℝ) 1 := by
    constructor
    · positivity
    · rw [div_lt_one h1m]; linarith
  have hy : t / (m + t) ∈ Set.Ioo (0:ℝ) 1 := by
    constructor
    · positivity
    · rw [div_lt_one hmt]; linarith
  have hxy : t / (1 - m) ≤ t / (m + t) := by
    rw [div_le_div_iff₀ h1m hmt]
    nlinarith
  exact sub_nonpos.mpr (Hfun_monotoneOn hx hy hxy)

lemma deriv_Gfun_nonneg {m t : ℝ} (hm0 : 0 < m) (hm1 : m < 1) (ht0 : 0 < t)
    (ht1 : t < 1 - m) (h : 1 - 2 * m ≤ t) : 0 ≤ deriv (Gfun m) t := by
  have h' := hasDerivAt_Gfun hm0 hm1 ht0 ht1
  rw [h'.deriv]
  have hden : 0 < t ^ 2 := by positivity
  apply div_nonneg _ (le_of_lt hden)
  have h1m : 0 < 1 - m := by linarith
  have hmt : 0 < m + t := by linarith
  have hx : t / (1 - m) ∈ Set.Ioo (0:ℝ) 1 := by
    constructor
    · positivity
    · rw [div_lt_one h1m]; linarith
  have hy : t / (m + t) ∈ Set.Ioo (0:ℝ) 1 := by
    constructor
    · positivity
    · rw [div_lt_one hmt]; linarith
  have hxy : t / (m + t) ≤ t / (1 - m) := by
    rw [div_le_div_iff₀ hmt h1m]
    nlinarith
  exact sub_nonneg.mpr (Hfun_monotoneOn hy hx hxy)

lemma Gfun_at_critical {m : ℝ} (hm0 : 0 < m) (hm : m < 1 / 2) :
    Gfun m (1 - 2 * m) = Real.log ((1 - m) / m) / (1 - 2 * m) := by
  have hm1 : m < 1 := by linarith
  have hne : (1 - 2 * m) ≠ 0 := by linarith
  have h1m : (1 : ℝ) - m ≠ 0 := by linarith
  have hmne : m ≠ 0 := ne_of_gt hm0
  have h1 : m + (1 - 2 * m) = 1 - m := by ring
  have h2 : 1 - m - (1 - 2 * m) = m := by ring
  unfold Gfun klDiv
  rw [h1, h2, Real.log_div h1m hmne, Real.log_div hmne h1m]
  have hnum : (1 - m) * (Real.log (1 - m) - Real.log m)
      + m * (Real.log m - Real.log (1 - m))
      = (1 - 2 * m) * (Real.log (1 - m) - Real.log m) := by ring
  rw [hnum]
  field_simp

lemma log_one_sub_bound {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    2 * u / (2 - u) ≤ -Real.log (1 - u) := by
  have h1u : 0 < 1 - u := by linarith
  have hx : 0 ≤ u / (1 - u) := div_nonneg hu0 (le_of_lt h1u)
  have h := Real.le_log_one_add_of_nonneg hx
  have h2u : 2 - u ≠ 0 := by linarith
  have h1 : 1 + u / (1 - u) = 1 / (1 - u) := by
    field_simp
    ring
  rw [h1, Real.log_div one_ne_zero (ne_of_gt h1u), Real.log_one] at h
  have h2 : 2 * (u / (1 - u)) / (u / (1 - u) + 2) = 2 * u / (2 - u) := by
    field_simp
    ring
  rw [h2] at h
  linarith

lemma klDiv_deriv_lower {m s : ℝ} (hm : 1 / 2 ≤ m) (hm1 : m < 1) (hs0 : 0 < s)
    (hs1 : s < 1 - m) :
    s / (m * (1 - m)) ≤ Real.log ((m + s) / m) - Real.log ((1 - m - s) / (1 - m)) := by
  have hm0 : 0 < m := by linarith
  have h1m : 0 < 1 - m := by linarith
  have hms : 0 < m + s := by linarith
  have h1ms : 0 < 1 - m - s := by linarith
  have hA : 0 < 2 * m + s := by linarith
  have hB : 0 < 2 * (1 - m) - s := by linarith
  
  have hlog1 : Real.log ((m + s) / m) = Real.log (1 + s / m) := by
    congr 1
    field_simp
  have hlog2 : Real.log ((1 - m - s) / (1 - m)) = Real.log (1 - s / (1 - m)) := by
    congr 1
    field_simp
  have hlow1 : 2 * s / (2 * m + s) ≤ Real.log (1 + s / m) := by
    have h := Real.le_log_one_add_of_nonneg (show 0 ≤ s / m by positivity)
    have h2 : 2 * (s / m) / (s / m + 2) = 2 * s / (2 * m + s) := by
      field_simp
      ring
    rw [h2] at h
    exact h
  have hlow2 : 2 * s / (2 * (1 - m) - s) ≤ -Real.log (1 - s / (1 - m)) := by
    have h := log_one_sub_bound (u := s / (1 - m)) (by positivity) (by
      rw [div_lt_one h1m]; linarith)
    have h2 : 2 * (s / (1 - m)) / (2 - s / (1 - m)) = 2 * s / (2 * (1 - m) - s) := by
      field_simp
    rw [h2] at h
    exact h
  rw [hlog1, hlog2]
  
  have hkey : s / (m * (1 - m)) ≤ 2 * s / (2 * m + s) + 2 * s / (2 * (1 - m) - s) := by
    have hsum : 2 * s / (2 * m + s) + 2 * s / (2 * (1 - m) - s)
        = 4 * s / ((2 * m + s) * (2 * (1 - m) - s)) := by
      field_simp
      ring
    rw [hsum]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg s, hs0, hm]
  linarith

theorem klDiv_ge_quadratic {m t : ℝ} (hm : 1 / 2 ≤ m) (hm1 : m < 1) (ht0 : 0 < t)
    (ht1 : t < 1 - m) :
    t ^ 2 / (2 * m * (1 - m)) ≤ klDiv m t := by
  have hm0 : 0 < m := by linarith
  have h1m : 0 < 1 - m := by linarith
  have hc : 0 < 2 * m * (1 - m) := by positivity
  set R : ℝ → ℝ := fun s => klDiv m s - s ^ 2 / (2 * m * (1 - m)) with hR
  have hcont : ContinuousOn R (Set.Icc 0 t) := by
    unfold R
    apply ContinuousOn.sub
    · 
      unfold klDiv
      apply ContinuousOn.add
      · apply ContinuousOn.mul
        · exact continuous_const.continuousOn.add continuousOn_id
        · apply ContinuousOn.log
          · exact ContinuousOn.div_const
              (continuous_const.continuousOn.add continuousOn_id) m
          · intro x hx
            have hx0 : 0 ≤ x := hx.1
            have h1 : 0 < m + x := by linarith
            positivity
      · apply ContinuousOn.mul
        · exact continuous_const.continuousOn.sub continuousOn_id
        · apply ContinuousOn.log
          · exact ContinuousOn.div_const
              (continuous_const.continuousOn.sub continuousOn_id) (1 - m)
          · intro x hx
            have hx1 : x ≤ t := hx.2
            have h1 : 0 < 1 - m - x := by linarith
            positivity
    · exact (continuous_id.continuousOn.pow 2).div_const _
  have hdiff : DifferentiableOn ℝ R (interior (Set.Icc 0 t)) := by
    intro x hx
    rw [interior_Icc] at hx
    have hD := hasDerivAt_klDiv hm0 hm1 hx.1 (by linarith [hx.2])
    have hq : HasDerivAt (fun s : ℝ => s ^ 2 / (2 * m * (1 - m))) (2 * x / (2 * m * (1 - m))) x := by
      have h := (hasDerivAt_pow 2 x).div_const (2 * m * (1 - m))
      convert h using 1
      norm_num
    have hR' : HasDerivAt R (Real.log ((m + x) / m) - Real.log ((1 - m - x) / (1 - m))
        - 2 * x / (2 * m * (1 - m))) x := hD.sub hq
    exact hR'.differentiableAt.differentiableWithinAt
  have hderiv : ∀ x ∈ interior (Set.Icc 0 t), 0 ≤ deriv R x := by
    intro x hx
    rw [interior_Icc] at hx
    have hD := hasDerivAt_klDiv hm0 hm1 hx.1 (by linarith [hx.2])
    have hq : HasDerivAt (fun s : ℝ => s ^ 2 / (2 * m * (1 - m))) (2 * x / (2 * m * (1 - m))) x := by
      have h := (hasDerivAt_pow 2 x).div_const (2 * m * (1 - m))
      convert h using 1
      norm_num
    have hR' : HasDerivAt R (Real.log ((m + x) / m) - Real.log ((1 - m - x) / (1 - m))
        - 2 * x / (2 * m * (1 - m))) x := hD.sub hq
    rw [hR'.deriv]
    have hlow := klDiv_deriv_lower hm hm1 hx.1 (by linarith [hx.2])
    have heq : 2 * x / (2 * m * (1 - m)) = x / (m * (1 - m)) := by
      field_simp
    rw [heq]
    linarith
  have hmono : MonotoneOn R (Set.Icc 0 t) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hcont hdiff hderiv
  have hRt : 0 ≤ R t := by
    have h0t : (0:ℝ) ∈ Set.Icc 0 t := ⟨le_rfl, ht0.le⟩
    have htt : t ∈ Set.Icc (0:ℝ) t := ⟨ht0.le, le_rfl⟩
    have := hmono h0t htt ht0.le
    have hR0 : R 0 = 0 := by simp [hR, klDiv]
    simpa [hR0] using this
  simp only [hR] at hRt
  have : 0 ≤ klDiv m t - t ^ 2 / (2 * m * (1 - m)) := hRt
  linarith

theorem Gfun_ge_gfun {m t : ℝ} (hm0 : 0 < m) (hm1 : m < 1) (ht0 : 0 < t)
    (ht1 : t < 1 - m) : gfun m ≤ Gfun m t := by
  rcases lt_or_ge m (1 / 2) with hm | hm
  · 
    have hg : gfun m = Real.log ((1 - m) / m) / (1 - 2 * m) := by
      rw [gfun, if_pos hm]
    rw [hg, ← Gfun_at_critical hm0 hm]
    have htle_or : t ≤ 1 - 2 * m ∨ 1 - 2 * m < t := le_or_gt t (1 - 2 * m)
    rcases htle_or with htle | htgt
    · 
      have hmono : AntitoneOn (Gfun m) (Set.Icc t (1 - 2 * m)) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc t (1 - 2 * m))
        · exact Gfun_continuousOn_Icc hm0 ht0 (by linarith)
        · intro x hx
          rw [interior_Icc] at hx
          exact (hasDerivAt_Gfun hm0 hm1 (by linarith [hx.1]) (by linarith [hx.2])).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          exact deriv_Gfun_nonpos hm0 hm1 (by linarith [hx.1]) (by linarith [hx.2]) (le_of_lt hx.2)
      exact hmono ⟨le_rfl, htle⟩ ⟨htle, le_rfl⟩ htle
    · 
      have hmono : MonotoneOn (Gfun m) (Set.Icc (1 - 2 * m) t) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc (1 - 2 * m) t)
        · exact Gfun_continuousOn_Icc hm0 (by linarith) ht1
        · intro x hx
          rw [interior_Icc] at hx
          exact (hasDerivAt_Gfun hm0 hm1 (by linarith [hx.1]) (by linarith [hx.2])).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          exact deriv_Gfun_nonneg hm0 hm1 (by linarith [hx.1]) (by linarith [hx.2]) (le_of_lt hx.1)
      exact hmono ⟨le_rfl, le_of_lt htgt⟩ ⟨le_of_lt htgt, le_rfl⟩ (le_of_lt htgt)
  · 
    have hg : gfun m = 1 / (2 * m * (1 - m)) := by
      rw [gfun, if_neg (not_lt.mpr hm)]
    rw [hg]
    have hk := klDiv_ge_quadratic hm hm1 ht0 ht1
    have hdiv : klDiv m t / t ^ 2 - 1 / (2 * m * (1 - m))
        = (klDiv m t - t ^ 2 / (2 * m * (1 - m))) / t ^ 2 := by
      field_simp
    have key : 0 ≤ klDiv m t / t ^ 2 - 1 / (2 * m * (1 - m)) := by
      rw [hdiv]
      apply div_nonneg _ (by positivity)
      linarith
    rw [Gfun]
    linarith

end

end Hoeffding

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Hoeffding

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]
variable {ι : Type*} [Fintype ι] [Nonempty ι]
variable {μ : Measure Ω}

def klBound (m t : ℝ) : ℝ :=
  (m / (m + t)) ^ (m + t) * ((1 - m) / (1 - m - t)) ^ (1 - m - t)

def a0 (m t : ℝ) : ℝ := (1 - m) * (m + t) / (m * (1 - m - t))

lemma a0_pos {m t : ℝ} (hm0 : 0 < m) (ht0 : 0 < t) (ht1 : t < 1 - m) : 0 < a0 m t := by
  have h1t : 0 < 1 - m - t := by linarith
  have h1m : 0 < 1 - m := by linarith
  unfold a0
  positivity

lemma one_lt_a0 {m t : ℝ} (hm0 : 0 < m) (hm1 : m < 1) (ht0 : 0 < t) (ht1 : t < 1 - m) :
    1 < a0 m t := by
  have h1t : 0 < 1 - m - t := by linarith
  unfold a0
  rw [lt_div_iff₀ (by positivity)]
  nlinarith

lemma one_sub_add_mul_a0 {m t : ℝ} (hm0 : 0 < m) (ht1 : t < 1 - m) :
    1 - m + m * a0 m t = (1 - m) / (1 - m - t) := by
  have hm : m ≠ 0 := ne_of_gt hm0
  have h1t : (1 - m - t) ≠ 0 := by linarith
  unfold a0
  field_simp
  ring

lemma mul_a0 {m t : ℝ} (hm0 : 0 < m) (ht1 : t < 1 - m) :
    m * a0 m t = (1 - m) * (m + t) / (1 - m - t) := by
  have hm : m ≠ 0 := ne_of_gt hm0
  have h1t : (1 - m - t) ≠ 0 := by linarith
  unfold a0
  field_simp

lemma exp_neg_klDiv_eq_a0 {m t : ℝ} (hm0 : 0 < m) (hm1 : m < 1) (ht0 : 0 < t)
    (ht1 : t < 1 - m) :
    Real.exp (-(klDiv m t)) = (a0 m t) ^ (-(m + t)) * ((1 - m) / (1 - (m + t))) := by
  have hq0 : 0 < m + t := by linarith
  have hc0 : 0 < 1 - m := by linarith
  have ha : 0 < a0 m t := a0_pos hm0 ht0 ht1
  have hqne : (m + t) ≠ 0 := ne_of_gt hq0
  have h1q : (1 : ℝ) - (m + t) ≠ 0 := by linarith
  have h1m : (1 : ℝ) - m ≠ 0 := ne_of_gt hc0
  have hmne : m ≠ 0 := ne_of_gt hm0
  have h1t' : (1 : ℝ) - m - t ≠ 0 := by linarith
  have h1qpos : 0 < 1 - (m + t) := by linarith
  have hpos : 0 < (a0 m t) ^ (-(m + t)) * ((1 - m) / (1 - (m + t))) := by positivity
  rw [show (a0 m t) ^ (-(m + t)) * ((1 - m) / (1 - (m + t)))
      = Real.exp (Real.log ((a0 m t) ^ (-(m + t)) * ((1 - m) / (1 - (m + t))))) from
      (Real.exp_log hpos).symm]
  congr 1
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_div h1m h1q, Real.log_rpow ha]
  have hsub : (1 : ℝ) - (m + t) = 1 - m - t := by ring
  have hlog_a0 : Real.log (a0 m t)
      = Real.log (1 - m) + Real.log (m + t) - Real.log m - Real.log (1 - (m + t)) := by
    unfold a0
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul h1m hqne, Real.log_mul hmne h1t', hsub]
    ring
  rw [hlog_a0]
  unfold klDiv
  rw [Real.log_div hqne hmne, Real.log_div h1t' h1m, hsub]
  ring

lemma exp_neg_klDiv_le_factor {m t h : ℝ} (hm0 : 0 < m) (hm1 : m < 1) (ht0 : 0 < t)
    (ht1 : t < 1 - m) :
    Real.exp (-(klDiv m t)) ≤
      Real.exp (-h * (t + m)) * (1 - m + m * Real.exp h) := by
  have hq0 : 0 < m + t := by linarith
  have hq1 : m + t < 1 := by linarith
  have hc0 : 0 < 1 - m := by linarith
  have h1t : 0 < 1 - m - t := by linarith
  have ha : 0 < a0 m t := a0_pos hm0 ht0 ht1
  have ha1 : 1 < a0 m t := one_lt_a0 hm0 hm1 ht0 ht1
  set s : ℝ := Real.exp h / a0 m t with hs
  have hs0 : 0 < s := by rw [hs]; exact div_pos (Real.exp_pos h) ha
  have hA : Real.exp h = s * a0 m t := by rw [hs]; field_simp
  
  have hexp : Real.exp (-h * (t + m)) = (Real.exp h) ^ (-(m + t)) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos h), Real.log_exp]
    congr 1
    ring
  
  have hAq : (Real.exp h) ^ (-(m + t)) = (a0 m t) ^ (-(m + t)) * s ^ (-(m + t)) := by
    rw [hA, Real.mul_rpow (x := s) (y := a0 m t) (le_of_lt hs0) (le_of_lt ha), mul_comm]
  
  have hlin : 1 - m + m * Real.exp h
      = (1 - m) * (1 - (m + t) + (m + t) * s) / (1 - (m + t)) := by
    rw [hA]
    rw [show m * (s * a0 m t) = s * (m * a0 m t) by ring, mul_a0 hm0 ht1]
    field_simp
    ring
  
  have hqne : (m + t) ≠ 0 := ne_of_gt hq0
  have h1q : (1 : ℝ) - (m + t) ≠ 0 := by linarith
  have hEq := exp_neg_klDiv_eq_a0 hm0 hm1 ht0 ht1
  
  have hAM : s ^ (m + t) ≤ 1 - (m + t) + (m + t) * s :=
    rpow_le_affine (le_of_lt hs0) (le_of_lt hq0) (le_of_lt hq1)
  have hsq_pos : 0 < s ^ (m + t) := Real.rpow_pos_of_pos hs0 (m + t)
  
  rw [hexp, hAq, hlin, hEq]
  have hEpos : 0 < (a0 m t) ^ (-(m + t)) * ((1 - m) / (1 - (m + t))) := by positivity
  have hRHS : (a0 m t) ^ (-(m + t)) * s ^ (-(m + t)) *
        ((1 - m) * (1 - (m + t) + (m + t) * s) / (1 - (m + t)))
      = ((a0 m t) ^ (-(m + t)) * ((1 - m) / (1 - (m + t)))) *
        (s ^ (-(m + t)) * (1 - (m + t) + (m + t) * s)) := by ring
  rw [hRHS]
  have hr : 1 ≤ s ^ (-(m + t)) * (1 - (m + t) + (m + t) * s) := by
    rw [Real.rpow_neg (le_of_lt hs0), ← div_eq_inv_mul, le_div_iff₀ hsq_pos]
    simpa using hAM
  calc (a0 m t) ^ (-(m + t)) * ((1 - m) / (1 - (m + t)))
      = (a0 m t) ^ (-(m + t)) * ((1 - m) / (1 - (m + t))) * 1 := by ring
    _ ≤ (a0 m t) ^ (-(m + t)) * ((1 - m) / (1 - (m + t))) *
          (s ^ (-(m + t)) * (1 - (m + t) + (m + t) * s)) := by
        apply mul_le_mul_of_nonneg_left hr (le_of_lt hEpos)

lemma factor_at_h0 {m t : ℝ} (hm0 : 0 < m) (hm1 : m < 1) (ht0 : 0 < t) (ht1 : t < 1 - m) :
    Real.exp (-(Real.log (a0 m t)) * (t + m)) * (1 - m + m * Real.exp (Real.log (a0 m t)))
      = Real.exp (-(klDiv m t)) := by
  have ha : 0 < a0 m t := a0_pos hm0 ht0 ht1
  have hexp : Real.exp (Real.log (a0 m t)) = a0 m t := Real.exp_log ha
  have h1 : Real.exp (-(Real.log (a0 m t)) * (t + m)) = (a0 m t) ^ (-(m + t)) := by
    rw [Real.rpow_def_of_pos ha]
    congr 1
    ring
  rw [hexp, h1, one_sub_add_mul_a0 hm0 ht1]
  have hsub : (1 : ℝ) - m - t = 1 - (m + t) := by ring
  rw [hsub]
  exact (exp_neg_klDiv_eq_a0 hm0 hm1 ht0 ht1).symm

lemma klBound_eq_exp_neg_klDiv {m t : ℝ} (hm0 : 0 < m) (hm1 : m < 1) (ht0 : 0 < t)
    (ht1 : t < 1 - m) :
    klBound m t = Real.exp (-(klDiv m t)) := by
  have hq0 : 0 < m + t := by linarith
  have hq1 : m + t < 1 := by linarith
  have hmne : m ≠ 0 := ne_of_gt hm0
  have hqne : (m + t) ≠ 0 := ne_of_gt hq0
  have h1m : (1 : ℝ) - m ≠ 0 := by linarith
  have h1t : (1 : ℝ) - m - t ≠ 0 := by linarith
  have h1 : 0 < m / (m + t) := by positivity
  have h2 : 0 < (1 - m) / (1 - m - t) := by positivity
  have hpos : 0 < klBound m t := by
    unfold klBound
    exact mul_pos (Real.rpow_pos_of_pos h1 _) (Real.rpow_pos_of_pos h2 _)
  rw [← Real.exp_log hpos]
  congr 1
  unfold klBound
  rw [Real.log_mul (Real.rpow_pos_of_pos h1 _).ne' (Real.rpow_pos_of_pos h2 _).ne',
    Real.log_rpow h1, Real.log_rpow h2]
  rw [Real.log_div hmne hqne, Real.log_div h1m h1t]
  unfold klDiv
  rw [Real.log_div hqne hmne, Real.log_div h1t h1m]
  ring

lemma gfun_ge_two {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) : 2 ≤ gfun m := by
  rcases lt_or_ge m (1 / 2) with hm | hm
  · have hg : gfun m = Real.log ((1 - m) / m) / (1 - 2 * m) := by
      rw [gfun, if_pos hm]
    rw [hg]
    have hpos : 0 < 1 - 2 * m := by linarith
    rw [le_div_iff₀ hpos]
    set s : ℝ := 1 - 2 * m with hs
    have hs0 : 0 < s := hpos
    have hs1 : s < 1 := by rw [hs]; linarith
    have hratio : (1 - m) / m = (1 + s) / (1 - s) := by
      rw [hs]; field_simp; ring
    have h1s : 0 < 1 - s := by linarith
    have hlog : Real.log ((1 + s) / (1 - s)) = Real.log (1 + 2 * s / (1 - s)) := by
      congr 1
      field_simp
      ring
    have hx : 0 ≤ 2 * s / (1 - s) := by positivity
    have hb := Real.le_log_one_add_of_nonneg hx
    have h2 : 2 * (2 * s / (1 - s)) / (2 * s / (1 - s) + 2) = 2 * s := by
      field_simp
      ring
    rw [h2] at hb
    rw [hratio, hlog]
    linarith
  · have hg : gfun m = 1 / (2 * m * (1 - m)) := by
      rw [gfun, if_neg (not_lt.mpr hm)]
    rw [hg]
    have h1m : 0 < 1 - m := by linarith
    have hle : 2 * m * (1 - m) ≤ 1 := by nlinarith [sq_nonneg (m - 1 / 2)]
    rw [le_div_iff₀ (by positivity)]
    nlinarith

lemma mgf_centered_le [IsProbabilityMeasure μ] {X : Ω → ℝ} {h : ℝ}
    (hm : AEMeasurable X μ) (hb : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc 0 1) :
    mgf (fun ω => X ω - μ[X]) μ h ≤
      (1 - μ[X] + μ[X] * Real.exp h) * Real.exp (-h * μ[X]) := by
  have hX := mgf_le_unit_interval (μ := μ) (h := h) hm hb
  have h1 : mgf (fun ω => X ω - μ[X]) μ h = mgf X μ h * Real.exp (h * (-(μ[X]))) := by
    have h := mgf_add_const (X := X) (μ := μ) (t := h) (-(μ[X]))
    simpa [sub_eq_add_neg] using h
  rw [h1]
  have h2 : Real.exp (h * (-(μ[X]))) = Real.exp (-h * μ[X]) := by
    congr 1
    ring
  rw [h2]
  exact mul_le_mul_of_nonneg_right hX (Real.exp_pos _).le

theorem theorem1_factor [IsProbabilityMeasure μ] {X : ι → Ω → ℝ}
    (h_indep : iIndepFun X μ) (hXm : ∀ i, Measurable (X i))
    (hb : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc 0 1)
    {t h : ℝ} (hh : 0 < h) :
    μ.real (tailEvent X μ t) ≤
      (Real.exp (-h * (t + meanX X μ)) * (1 - meanX X μ + meanX X μ * Real.exp h)) ^
        Fintype.card ι := by
  set N : ℕ := Fintype.card ι with hN
  set m : ℝ := meanX X μ with hm
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    rw [hN]; exact_mod_cast Fintype.card_pos
  
  have hμ : ∀ i, μ[X i] ∈ Set.Icc (0 : ℝ) 1 := by
    intro i
    have hint : Integrable (X i) μ := Integrable.of_mem_Icc 0 1 (hXm i).aemeasurable (hb i)
    constructor
    · exact integral_nonneg_of_ae ((hb i).mono fun ω hω => hω.1)
    · have hle : ∀ᵐ ω ∂μ, X i ω ≤ (1 : ℝ) := (hb i).mono fun ω hω => hω.2
      have h := integral_mono_ae hint (integrable_const (1 : ℝ)) hle
      simpa using h
  have hsum_int : ∑ i, μ[X i] = (N : ℝ) * m := by
    rw [hm, hN]
    exact sum_integral_eq_card_mul_meanX X μ
  have hm_nonneg : 0 ≤ m := by
    rw [hm, meanX]
    apply div_nonneg _ (le_of_lt hNpos)
    exact Finset.sum_nonneg (fun i _ => (hμ i).1)
  have hm_le : m ≤ 1 := by
    rw [hm, meanX, div_le_one (by positivity : (0 : ℝ) < (Fintype.card ι : ℝ))]
    calc ∑ i, μ[X i] ≤ ∑ _ : ι, (1 : ℝ) := Finset.sum_le_sum (fun i _ => (hμ i).2)
      _ = (Fintype.card ι : ℝ) := by simp
  
  have hall : ∀ᵐ ω ∂μ, ∀ i, X i ω ∈ Set.Icc (0 : ℝ) 1 := Filter.eventually_all.mpr hb
  
  have hsum_meas : Measurable (sumX X) := by
    have h : sumX X = fun ω => ∑ i, X i ω := rfl
    rw [h]
    exact Finset.measurable_sum _ (fun i _ => hXm i)
  have hmeas : AEStronglyMeasurable
      (fun ω => Real.exp (h * (sumX X ω - ∑ i, μ[X i]))) μ :=
    (((hsum_meas.sub measurable_const).const_mul h).exp).aestronglyMeasurable
  have h_int : Integrable (fun ω => Real.exp (h * (sumX X ω - ∑ i, μ[X i]))) μ := by
    refine Integrable.of_bound hmeas (Real.exp (h * (N : ℝ))) ?_
    filter_upwards [hall] with ω hω
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    apply Real.exp_le_exp.mpr
    have hXsum : sumX X ω ≤ (N : ℝ) := by
      rw [sumX_apply, hN]
      calc ∑ i, X i ω ≤ ∑ _ : ι, (1 : ℝ) := Finset.sum_le_sum (fun i _ => (hω i).2)
        _ = (Fintype.card ι : ℝ) := by simp
    have hμsum : 0 ≤ ∑ i, μ[X i] := Finset.sum_nonneg (fun i _ => (hμ i).1)
    nlinarith [mul_le_mul_of_nonneg_left (by linarith : sumX X ω - ∑ i, μ[X i] ≤ (N : ℝ)) hh.le]
  
  have hcher := chernoff_bound (μ := μ) X (t := t) (h := h) hh h_int
  rw [mgf_sum_centered (μ := μ) h_indep (fun i => (hXm i).aemeasurable) h] at hcher
  
  have hprod : ∏ i, mgf (fun ω => X i ω - μ[X i]) μ h ≤
      ∏ i, ((1 - μ[X i] + μ[X i] * Real.exp h) * Real.exp (-h * μ[X i])) := by
    apply Finset.prod_le_prod₀
    · intro i _
      exact mgf_nonneg
    · intro i _
      exact mgf_centered_le (hXm i).aemeasurable (hb i)
  
  have hprod_exp : ∏ i, Real.exp (-h * μ[X i]) = Real.exp (-h * ∑ i, μ[X i]) := by
    rw [← Real.exp_sum, ← Finset.mul_sum]
  have ha_nonneg : ∀ i, 0 ≤ 1 - μ[X i] + μ[X i] * Real.exp h := by
    intro i
    have h1 := (hμ i).1
    have h2 := (hμ i).2
    nlinarith [Real.exp_pos h]
  have hsum_a : ∑ i, (1 - μ[X i] + μ[X i] * Real.exp h)
      = (N : ℝ) * (1 - m + m * Real.exp h) := by
    have h1 : ∀ i, 1 - μ[X i] + μ[X i] * Real.exp h
        = 1 + μ[X i] * (Real.exp h - 1) := by
      intro i; ring
    simp only [h1]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum_int, hN]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    push_cast
    ring
  have hmean_a : (∑ i, (1 - μ[X i] + μ[X i] * Real.exp h)) / (N : ℝ)
      = 1 - m + m * Real.exp h := by
    rw [hsum_a]
    field_simp
  have hAM : ∏ i, (1 - μ[X i] + μ[X i] * Real.exp h)
      ≤ (1 - m + m * Real.exp h) ^ N := by
    have h := prod_le_pow_mean (a := fun i => 1 - μ[X i] + μ[X i] * Real.exp h) ha_nonneg
    rw [hmean_a] at h
    simpa [hN] using h
  
  calc μ.real (tailEvent X μ t)
      ≤ Real.exp (-h * ((Fintype.card ι : ℝ) * t)) *
          ∏ i, mgf (fun ω => X i ω - μ[X i]) μ h := hcher
    _ ≤ Real.exp (-h * ((Fintype.card ι : ℝ) * t)) *
          ∏ i, ((1 - μ[X i] + μ[X i] * Real.exp h) * Real.exp (-h * μ[X i])) := by
        gcongr
    _ = Real.exp (-h * (N * t)) *
          ((∏ i, (1 - μ[X i] + μ[X i] * Real.exp h)) * Real.exp (-h * (N * m))) := by
        rw [Finset.prod_mul_distrib, hprod_exp, hsum_int, hN]
    _ ≤ Real.exp (-h * (N * t)) *
          ((1 - m + m * Real.exp h) ^ N * Real.exp (-h * (N * m))) := by
        gcongr
    _ = (Real.exp (-h * (t + m)) * (1 - m + m * Real.exp h)) ^ N := by
        rw [mul_pow]
        have e1 : Real.exp (-h * ((Fintype.card ι : ℝ) * t)) *
            Real.exp (-h * ((Fintype.card ι : ℝ) * m))
            = (Real.exp (-h * (t + m))) ^ Fintype.card ι := by
          rw [← Real.exp_add, ← Real.exp_nat_mul]
          congr 1
          push_cast
          ring
        rw [show Real.exp (-h * (N * t)) *
              ((1 - m + m * Real.exp h) ^ N * Real.exp (-h * (N * m)))
            = (Real.exp (-h * (N * t)) * Real.exp (-h * (N * m))) * (1 - m + m * Real.exp h) ^ N
            by ring]
        have e2 : Real.exp (-h * (N * t)) * Real.exp (-h * (N * m))
            = (Real.exp (-h * (t + m))) ^ N := by
          rw [← Real.exp_add, ← Real.exp_nat_mul]
          congr 1
          push_cast
          ring
        rw [e2]

theorem theorem1_sharp [IsProbabilityMeasure μ] {X : ι → Ω → ℝ}
    (h_indep : iIndepFun X μ) (hXm : ∀ i, Measurable (X i))
    (hb : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc 0 1)
    {t : ℝ} (hm0 : 0 < meanX X μ) (hm1 : meanX X μ < 1)
    (ht0 : 0 < t) (ht1 : t < 1 - meanX X μ) :
    μ.real (tailEvent X μ t) ≤ (klBound (meanX X μ) t) ^ Fintype.card ι := by
  have h0pos : 0 < Real.log (a0 (meanX X μ) t) :=
    Real.log_pos (one_lt_a0 hm0 hm1 ht0 ht1)
  have hfac := theorem1_factor (μ := μ) h_indep hXm hb
    (t := t) (h := Real.log (a0 (meanX X μ) t)) h0pos
  rw [factor_at_h0 hm0 hm1 ht0 ht1] at hfac
  rw [klBound_eq_exp_neg_klDiv hm0 hm1 ht0 ht1]
  exact hfac

theorem theorem1_mid [IsProbabilityMeasure μ] {X : ι → Ω → ℝ}
    (h_indep : iIndepFun X μ) (hXm : ∀ i, Measurable (X i))
    (hb : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc 0 1)
    {t : ℝ} (hm0 : 0 < meanX X μ) (hm1 : meanX X μ < 1)
    (ht0 : 0 < t) (ht1 : t < 1 - meanX X μ) :
    μ.real (tailEvent X μ t) ≤
      Real.exp (-(Fintype.card ι : ℝ) * t ^ 2 * gfun (meanX X μ)) := by
  have hsharp := theorem1_sharp (μ := μ) h_indep hXm hb hm0 hm1 ht0 ht1
  calc μ.real (tailEvent X μ t)
      ≤ (klBound (meanX X μ) t) ^ Fintype.card ι := hsharp
    _ = Real.exp (-(Fintype.card ι : ℝ) * klDiv (meanX X μ) t) := by
        rw [klBound_eq_exp_neg_klDiv hm0 hm1 ht0 ht1, ← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
    _ ≤ Real.exp (-(Fintype.card ι : ℝ) * t ^ 2 * gfun (meanX X μ)) := by
        apply Real.exp_le_exp.mpr
        have hg := Gfun_ge_gfun hm0 hm1 ht0 ht1
        have htne : t ≠ 0 := ne_of_gt ht0
        have hD : klDiv (meanX X μ) t = t ^ 2 * Gfun (meanX X μ) t := by
          unfold Gfun
          field_simp
        have hq : t ^ 2 * gfun (meanX X μ) ≤ klDiv (meanX X μ) t := by
          rw [hD]
          exact mul_le_mul_of_nonneg_left hg (sq_nonneg t)
        have hn : 0 ≤ (Fintype.card ι : ℝ) := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hq hn]

theorem theorem1_simple [IsProbabilityMeasure μ] {X : ι → Ω → ℝ}
    (h_indep : iIndepFun X μ) (hXm : ∀ i, Measurable (X i))
    (hb : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc 0 1)
    {t : ℝ} (hm0 : 0 < meanX X μ) (hm1 : meanX X μ < 1)
    (ht0 : 0 < t) (ht1 : t < 1 - meanX X μ) :
    μ.real (tailEvent X μ t) ≤ Real.exp (-2 * (Fintype.card ι : ℝ) * t ^ 2) := by
  have hmid := theorem1_mid (μ := μ) h_indep hXm hb hm0 hm1 ht0 ht1
  calc μ.real (tailEvent X μ t)
      ≤ Real.exp (-(Fintype.card ι : ℝ) * t ^ 2 * gfun (meanX X μ)) := hmid
    _ ≤ Real.exp (-2 * (Fintype.card ι : ℝ) * t ^ 2) := by
        apply Real.exp_le_exp.mpr
        have hg := gfun_ge_two hm0 hm1
        have hn : 0 ≤ (Fintype.card ι : ℝ) := by positivity
        have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
        have h2 : 2 * (Fintype.card ι : ℝ) * t ^ 2
            ≤ (Fintype.card ι : ℝ) * t ^ 2 * gfun (meanX X μ) := by
          calc 2 * (Fintype.card ι : ℝ) * t ^ 2
              = (Fintype.card ι : ℝ) * t ^ 2 * 2 := by ring
            _ ≤ (Fintype.card ι : ℝ) * t ^ 2 * gfun (meanX X μ) := by
                exact mul_le_mul_of_nonneg_left hg (mul_nonneg hn ht2)
        linarith

theorem theorem1 [IsProbabilityMeasure μ] {X : ι → Ω → ℝ}
    (h_indep : iIndepFun X μ) (hXm : ∀ i, Measurable (X i))
    (hb : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc 0 1)
    {t : ℝ} (hm0 : 0 < meanX X μ) (hm1 : meanX X μ < 1)
    (ht0 : 0 < t) (ht1 : t < 1 - meanX X μ) :
    μ.real (tailEvent X μ t) ≤ (klBound (meanX X μ) t) ^ Fintype.card ι ∧
    μ.real (tailEvent X μ t) ≤ Real.exp (-(Fintype.card ι : ℝ) * t ^ 2 * gfun (meanX X μ)) ∧
    μ.real (tailEvent X μ t) ≤ Real.exp (-2 * (Fintype.card ι : ℝ) * t ^ 2) :=
  ⟨theorem1_sharp (μ := μ) h_indep hXm hb hm0 hm1 ht0 ht1,
   theorem1_mid (μ := μ) h_indep hXm hb hm0 hm1 ht0 ht1,
   theorem1_simple (μ := μ) h_indep hXm hb hm0 hm1 ht0 ht1⟩

end

end Hoeffding

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Hoeffding

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]
variable {ι : Type*} [Fintype ι] [Nonempty ι]
variable {μ : Measure Ω}

def s2bar (X : ι → Ω → ℝ) (μ : Measure Ω) : ℝ :=
  (∑ i, variance (X i) μ) / (Fintype.card ι : ℝ)

def Rfun (b s2 h : ℝ) : ℝ :=
  b ^ 2 / (b ^ 2 + s2) * Real.exp (-(s2 / b) * h) + s2 / (b ^ 2 + s2) * Real.exp (b * h)

def h1fun (b s2 t : ℝ) : ℝ :=
  Real.log ((1 + b * t / s2) / (1 - t / b)) / (b + s2 / b)

def bennettPhi (x : ℝ) : ℝ := (1 + x) * Real.log (1 + x) - x

lemma Rfun_eq_f3arg {b s2 h : ℝ} (hb : 0 < b) (hs2 : 0 ≤ s2) :
    f3arg (b * h) (s2 / b ^ 2) = Rfun b s2 h := by
  unfold f3arg Rfun
  have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb.ne'
  have hd : b ^ 2 + s2 ≠ 0 := by positivity
  have h1 : 1 + s2 / b ^ 2 = (b ^ 2 + s2) / b ^ 2 := by field_simp
  have he1 : Real.exp (-(b * h) * (s2 / b ^ 2)) = Real.exp (-(s2 / b) * h) := by
    congr 1
    field_simp
  have hc1 : 1 / ((b ^ 2 + s2) / b ^ 2) = b ^ 2 / (b ^ 2 + s2) := by field_simp
  have hc2 : (s2 / b ^ 2) / ((b ^ 2 + s2) / b ^ 2) = s2 / (b ^ 2 + s2) := by field_simp
  rw [h1, hc1, he1, hc2]

lemma f3arg_pos {c u : ℝ} (hc : 0 < c) (hu : 0 ≤ u) : 0 < f3arg c u := by
  unfold f3arg
  have h1 : 0 < 1 + u := by linarith
  have h4 : 0 < 1 / (1 + u) * Real.exp (-c * u) :=
    mul_pos (one_div_pos.mpr h1) (Real.exp_pos _)
  have h5 : 0 ≤ u / (1 + u) * Real.exp c :=
    mul_nonneg (div_nonneg hu h1.le) (Real.exp_pos c).le
  linarith

lemma sq_div_two_le_exp_sub {c : ℝ} (hc : 0 ≤ c) : c ^ 2 / 2 ≤ Real.exp c - 1 - c := by
  have hderiv : ∀ x : ℝ, 0 ≤ x →
      HasDerivAt (fun y : ℝ => Real.exp y - 1 - y - y ^ 2 / 2) (Real.exp x - 1 - x) x := by
    intro x _
    have hexp : HasDerivAt Real.exp (Real.exp x) x := Real.hasDerivAt_exp x
    have hid : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
    have hid2 : HasDerivAt (fun y : ℝ => y ^ 2 / 2) (x) x := by
      have h := ((hasDerivAt_pow 2 x).div_const 2)
      convert h using 1
      norm_num
    have h := ((hexp.sub (hasDerivAt_const x (1:ℝ))).sub hid).sub hid2
    convert h using 1
    ring
  have hmono : MonotoneOn (fun y : ℝ => Real.exp y - 1 - y - y ^ 2 / 2) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · fun_prop
    · intro x hx
      rw [interior_Ici] at hx
      exact (hderiv x hx.le).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(hderiv x hx.le).deriv]
      nlinarith [Real.add_one_le_exp x]
  have h0 : (fun y : ℝ => Real.exp y - 1 - y - y ^ 2 / 2) 0 = 0 := by norm_num
  have := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hc) hc
  rw [h0] at this
  linarith

lemma f3_le_linear {c u : ℝ} (hc : 0 < c) (hu : 0 ≤ u) :
    f3 c u ≤ (Real.exp c - 1 - c) * u := by
  have h1u : 0 < 1 + u := by linarith
  have hconv : 0 < f3arg c u := f3arg_pos hc hu
  have hlog := Real.log_le_sub_one_of_pos hconv
  have hexp_upper : Real.exp (-(c * u)) ≤ 1 - c * u + c ^ 2 * u ^ 2 / 2 := by
    have h := exp_le_one_add_add_sq_div_two_of_nonpos (x := -(c * u)) (by nlinarith)
    have hsq : (-(c * u)) ^ 2 = c ^ 2 * u ^ 2 := by ring
    linarith
  have hc2 := sq_div_two_le_exp_sub hc.le
  have harg_eq : f3arg c u = (Real.exp (-(c * u)) + u * Real.exp c) / (1 + u) := by
    unfold f3arg
    field_simp
  have hconv_le : f3arg c u - 1 ≤ (Real.exp c - 1 - c) * u := by
    rw [harg_eq, show (Real.exp (-(c * u)) + u * Real.exp c) / (1 + u) - 1
        = (Real.exp (-(c * u)) + u * Real.exp c - (1 + u)) / (1 + u) by field_simp]
    rw [div_le_iff₀ h1u]
    nlinarith [hexp_upper, hc2, sq_nonneg u, hu, hc]
  rw [f3]
  linarith

lemma bennett_min {S n b t : ℝ} (hS : 0 < S) (hb : 0 < b) (hn : 0 < n) (ht : 0 < t) :
    ∀ h : ℝ, 0 < h →
      -(S / b ^ 2) * bennettPhi (b * n * t / S)
        ≤ -h * (n * t) + (Real.exp (b * h) - 1 - b * h) * (S / b ^ 2) := by
  intro h hh
  set u := b * h with hu_def
  set u0 := Real.log (1 + b * n * t / S) with hu0_def
  have hx0 : 0 < 1 + b * n * t / S := by positivity
  have hexp0 : Real.exp u0 = 1 + b * n * t / S := Real.exp_log hx0
  have htan : Real.exp u0 * (1 + (u - u0)) ≤ Real.exp u := by
    have h1 : 1 + (u - u0) ≤ Real.exp (u - u0) := by
      linarith [Real.add_one_le_exp (u - u0)]
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos u0).le
    have h3 : Real.exp u0 * Real.exp (u - u0) = Real.exp u := by
      rw [← Real.exp_add, show u0 + (u - u0) = u by ring]
    linarith
  have hkey : (Real.exp u0 - 1) * (u - u0) ≤ (Real.exp u - 1 - u) - (Real.exp u0 - 1 - u0) := by
    nlinarith [htan]
  have hSle : 0 ≤ S / b ^ 2 := by positivity
  have hE : -h * (n * t) + (Real.exp u - 1 - u) * (S / b ^ 2)
      - (-(S / b ^ 2) * bennettPhi (b * n * t / S))
      = (S / b ^ 2) * ((Real.exp u - 1 - u) - (Real.exp u0 - 1 - u0)) - (n * t) * (h - u0 / b) := by
    unfold bennettPhi
    rw [hexp0, hu_def, hu0_def]
    field_simp
    ring
  have hnt : (n * t) * (h - u0 / b) ≤ (S / b ^ 2) * ((Real.exp u - 1 - u) - (Real.exp u0 - 1 - u0)) := by
    have h1 : (S / b ^ 2) * ((Real.exp u0 - 1) * (u - u0))
        ≤ (S / b ^ 2) * ((Real.exp u - 1 - u) - (Real.exp u0 - 1 - u0)) :=
      mul_le_mul_of_nonneg_left hkey hSle
    have h2 : (n * t) * (h - u0 / b) = (S / b ^ 2) * ((Real.exp u0 - 1) * (u - u0)) := by
      rw [hexp0, hu_def]
      field_simp
      ring
    linarith
  have := hE
  linarith

lemma bennett_min_eq {S n b t h : ℝ} (hS : 0 < S) (hb : 0 < b)
    (hx : 0 < 1 + b * n * t / S) (hh : h = Real.log (1 + b * n * t / S) / b) :
    -h * (n * t) + (Real.exp (b * h) - 1 - b * h) * (S / b ^ 2)
      = -(S / b ^ 2) * bennettPhi (b * n * t / S) := by
  have hSne : S ≠ 0 := hS.ne'
  have hbne : b ≠ 0 := hb.ne'
  have hbh : b * h = Real.log (1 + b * n * t / S) := by
    rw [hh]
    field_simp
  have hexp : Real.exp (b * h) = 1 + b * n * t / S := by rw [hbh, Real.exp_log hx]
  unfold bennettPhi
  rw [hexp, hbh, hh]
  field_simp
  ring

theorem theorem3_mgf_product [IsProbabilityMeasure μ] {X : ι → Ω → ℝ} {b : ℝ} (hb : 0 < b)
    (h_indep : iIndepFun X μ) (hXm : ∀ i, Measurable (X i))
    (hX2 : ∀ i, MemLp (X i) 2 μ)
    (hXle : ∀ i, ∀ᵐ ω ∂μ, X i ω ≤ b)
    (hmean : ∀ i, μ[X i] = 0)
    {t h : ℝ} (hh : 0 < h) :
    μ.real {ω | (Fintype.card ι : ℝ) * t ≤ sumX X ω} ≤
      Real.exp (-h * ((Fintype.card ι : ℝ) * t)) *
        ∏ i, (b ^ 2 / (b ^ 2 + variance (X i) μ) * Real.exp (-(variance (X i) μ / b) * h)
              + variance (X i) μ / (b ^ 2 + variance (X i) μ) * Real.exp (b * h)) := by
  have hsum_meas : Measurable (sumX X) := by
    have h : sumX X = fun ω => ∑ i, X i ω := rfl
    rw [h]
    exact Finset.measurable_sum _ (fun i _ => hXm i)
  have hall : ∀ᵐ ω ∂μ, ∀ i, X i ω ≤ b := Filter.eventually_all.mpr hXle
  have hbdd : ∀ᵐ ω ∂μ, sumX X ω ≤ (Fintype.card ι : ℝ) * b := by
    filter_upwards [hall] with ω hω
    calc sumX X ω = ∑ i, X i ω := rfl
      _ ≤ ∑ _ : ι, b := Finset.sum_le_sum (fun i _ => hω i)
      _ = (Fintype.card ι : ℝ) * b := by simp [Finset.sum_const, nsmul_eq_mul]
  have h_int : Integrable (fun ω => Real.exp (h * sumX X ω)) μ := by
    refine Integrable.of_bound (hsum_meas.const_mul h).exp.aestronglyMeasurable
      (Real.exp (h * ((Fintype.card ι : ℝ) * b))) ?_
    filter_upwards [hbdd] with ω hω
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hω hh.le]
  have hcher : μ.real {ω | (Fintype.card ι : ℝ) * t ≤ sumX X ω} ≤
      Real.exp (-h * ((Fintype.card ι : ℝ) * t)) * mgf (sumX X) μ h := by
    have h := measure_ge_le_exp_mul_mgf (μ := μ) (X := sumX X) (t := h)
      ((Fintype.card ι : ℝ) * t) hh.le h_int
    simpa using h
  have hmgf : mgf (sumX X) μ h = ∏ i, mgf (X i) μ h := by
    have h := h_indep.mgf_sum₀ (t := h) (fun i => (hXm i).aemeasurable) Finset.univ
    have hf : sumX X = ∑ i ∈ (Finset.univ : Finset ι), X i := by
      funext ω
      simp [sumX]
    rw [hf, h]
  have hprod : ∏ i, mgf (X i) μ h ≤
      ∏ i, (b ^ 2 / (b ^ 2 + variance (X i) μ) * Real.exp (-(variance (X i) μ / b) * h)
            + variance (X i) μ / (b ^ 2 + variance (X i) μ) * Real.exp (b * h)) := by
    apply Finset.prod_le_prod₀
    · intro i _; exact mgf_nonneg
    · intro i _; exact lemma2 hb (hXm i).aemeasurable (hX2 i) (hXle i) (hmean i) rfl hh
  calc μ.real {ω | (Fintype.card ι : ℝ) * t ≤ sumX X ω}
      ≤ Real.exp (-h * ((Fintype.card ι : ℝ) * t)) * ∏ i, mgf (X i) μ h := by
        rw [← hmgf]; exact hcher
    _ ≤ Real.exp (-h * ((Fintype.card ι : ℝ) * t)) *
        ∏ i, (b ^ 2 / (b ^ 2 + variance (X i) μ) * Real.exp (-(variance (X i) μ / b) * h)
              + variance (X i) μ / (b ^ 2 + variance (X i) μ) * Real.exp (b * h)) := by
        gcongr

theorem theorem3_jensen {b h : ℝ} (hb : 0 < b) (hh : 0 < h) {s2 : ι → ℝ}
    (hs2 : ∀ i, 0 ≤ s2 i) :
    ∑ i, (1 / (Fintype.card ι : ℝ)) * f3 (b * h) (s2 i / b ^ 2)
      ≤ f3 (b * h) ((1 / (Fintype.card ι : ℝ)) * ∑ i, s2 i / b ^ 2) := by
  have hc : 0 < b * h := mul_pos hb hh
  have hconc := f3_concaveOn hc
  have hmem : ∀ i ∈ (Finset.univ : Finset ι), s2 i / b ^ 2 ∈ Set.Ici (0:ℝ) :=
    fun i _ => div_nonneg (hs2 i) (sq_nonneg b)
  have hw : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ (1 / (Fintype.card ι : ℝ) : ℝ) :=
    fun i _ => by positivity
  have hw1 : ∑ i : ι, (1 / (Fintype.card ι : ℝ) : ℝ) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have : (Fintype.card ι : ℝ) ≠ 0 := by positivity
    field_simp
  have h := hconc.le_map_sum (t := (Finset.univ : Finset ι)) hw hw1 hmem
  simpa [smul_eq_mul, Finset.mul_sum] using h

theorem theorem3_4_22 [IsProbabilityMeasure μ] {X : ι → Ω → ℝ} {b : ℝ} (hb : 0 < b)
    (h_indep : iIndepFun X μ) (hXm : ∀ i, Measurable (X i))
    (hX2 : ∀ i, MemLp (X i) 2 μ)
    (hXle : ∀ i, ∀ᵐ ω ∂μ, X i ω ≤ b)
    (hmean : ∀ i, μ[X i] = 0)
    {t h : ℝ} (hh : 0 < h) (ht0 : 0 < t) (htb : t < b) :
    μ.real {ω | (Fintype.card ι : ℝ) * t ≤ sumX X ω} ≤
      (b ^ 2 / (b ^ 2 + s2bar X μ) * Real.exp (-(t + s2bar X μ / b) * h)
        + s2bar X μ / (b ^ 2 + s2bar X μ) * Real.exp ((b - t) * h)) ^ Fintype.card ι := by
  have hs2 : ∀ i, 0 ≤ variance (X i) μ := fun i => variance_nonneg _ _
  have hs2bar : 0 ≤ s2bar X μ := by
    rw [s2bar]
    exact div_nonneg (Finset.sum_nonneg (fun i _ => hs2 i)) (by positivity)
  have h20 := theorem3_mgf_product hb h_indep hXm hX2 hXle hmean (t := t) (h := h) hh
  
  have hfi : ∀ i, (b ^ 2 / (b ^ 2 + variance (X i) μ) * Real.exp (-(variance (X i) μ / b) * h)
        + variance (X i) μ / (b ^ 2 + variance (X i) μ) * Real.exp (b * h))
      = Real.exp (f3 (b * h) (variance (X i) μ / b ^ 2)) := by
    intro i
    have hpos : 0 < f3arg (b * h) (variance (X i) μ / b ^ 2) :=
      f3arg_pos (mul_pos hb hh) (div_nonneg (hs2 i) (sq_nonneg b))
    have hfg := Rfun_eq_f3arg (s2 := variance (X i) μ) (h := h) hb (hs2 i)
    have hR : Rfun b (variance (X i) μ) h
        = b ^ 2 / (b ^ 2 + variance (X i) μ) * Real.exp (-(variance (X i) μ / b) * h)
          + variance (X i) μ / (b ^ 2 + variance (X i) μ) * Real.exp (b * h) := rfl
    rw [← hR, ← hfg, f3, Real.exp_log hpos]
  have hcard_s2bar : (Fintype.card ι : ℝ) * s2bar X μ = ∑ i, variance (X i) μ := by
    rw [s2bar, mul_comm]
    exact div_mul_cancel₀ _ card_ne_zero
  have hsum_s2 : ∑ i, variance (X i) μ / b ^ 2 = (Fintype.card ι : ℝ) * (s2bar X μ / b ^ 2) := by
    calc ∑ i, variance (X i) μ / b ^ 2
        = (∑ i, variance (X i) μ) / b ^ 2 :=
          (Finset.sum_div (Finset.univ : Finset ι) (fun i => variance (X i) μ) (b ^ 2)).symm
      _ = ((Fintype.card ι : ℝ) * s2bar X μ) / b ^ 2 := by rw [← hcard_s2bar]
      _ = (Fintype.card ι : ℝ) * (s2bar X μ / b ^ 2) := by
          have hb2 : (b:ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hb.ne'
          field_simp
  have hJ := theorem3_jensen (ι := ι) hb hh hs2
  rw [hsum_s2] at hJ
  have hcard : (1 / (Fintype.card ι : ℝ)) * ((Fintype.card ι : ℝ) * (s2bar X μ / b ^ 2))
      = s2bar X μ / b ^ 2 := by
    have hn : (Fintype.card ι : ℝ) ≠ 0 := card_ne_zero
    field_simp
  rw [hcard] at hJ
  have hJ' : ∑ i, f3 (b * h) (variance (X i) μ / b ^ 2)
      ≤ (Fintype.card ι : ℝ) * f3 (b * h) (s2bar X μ / b ^ 2) := by
    have hn : (0:ℝ) < (Fintype.card ι : ℝ) := card_pos
    have hsum_eq : ∑ i, f3 (b * h) (variance (X i) μ / b ^ 2)
        = (Fintype.card ι : ℝ) *
            ∑ i, (1 / (Fintype.card ι : ℝ)) * f3 (b * h) (variance (X i) μ / b ^ 2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      have hc : (Fintype.card ι : ℝ) ≠ 0 := card_ne_zero
      field_simp
    rw [hsum_eq]
    exact mul_le_mul_of_nonneg_left hJ hn.le
  have hprod : ∏ i, (b ^ 2 / (b ^ 2 + variance (X i) μ) * Real.exp (-(variance (X i) μ / b) * h)
        + variance (X i) μ / (b ^ 2 + variance (X i) μ) * Real.exp (b * h))
      ≤ Real.exp ((Fintype.card ι : ℝ) * f3 (b * h) (s2bar X μ / b ^ 2)) := by
    simp only [hfi]
    rw [← Real.exp_sum]
    apply Real.exp_le_exp.mpr
    exact hJ'
  have hR : Real.exp (f3 (b * h) (s2bar X μ / b ^ 2)) = Rfun b (s2bar X μ) h := by
    have hpos : 0 < f3arg (b * h) (s2bar X μ / b ^ 2) :=
      f3arg_pos (mul_pos hb hh) (div_nonneg hs2bar (sq_nonneg b))
    have h := Rfun_eq_f3arg (s2 := s2bar X μ) (h := h) hb hs2bar
    rw [f3, ← h, Real.exp_log hpos]
  have hfac : Real.exp (-h * ((Fintype.card ι : ℝ) * t)) *
      Real.exp ((Fintype.card ι : ℝ) * f3 (b * h) (s2bar X μ / b ^ 2))
      = (b ^ 2 / (b ^ 2 + s2bar X μ) * Real.exp (-(t + s2bar X μ / b) * h)
          + s2bar X μ / (b ^ 2 + s2bar X μ) * Real.exp ((b - t) * h)) ^ Fintype.card ι := by
    have e1 : Real.exp (-(t + s2bar X μ / b) * h)
        = Real.exp (-t * h) * Real.exp (-(s2bar X μ / b) * h) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have e2 : Real.exp ((b - t) * h) = Real.exp (-t * h) * Real.exp (b * h) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hbase : b ^ 2 / (b ^ 2 + s2bar X μ) * Real.exp (-(t + s2bar X μ / b) * h)
          + s2bar X μ / (b ^ 2 + s2bar X μ) * Real.exp ((b - t) * h)
        = Real.exp (-t * h) * Rfun b (s2bar X μ) h := by
      rw [e1, e2]
      unfold Rfun
      ring
    rw [hbase, ← hR, ← Real.exp_add, ← Real.exp_add, ← Real.exp_nat_mul]
    congr 1
    ring
  calc μ.real {ω | (Fintype.card ι : ℝ) * t ≤ sumX X ω}
      ≤ Real.exp (-h * ((Fintype.card ι : ℝ) * t)) *
          ∏ i, (b ^ 2 / (b ^ 2 + variance (X i) μ) * Real.exp (-(variance (X i) μ / b) * h)
                + variance (X i) μ / (b ^ 2 + variance (X i) μ) * Real.exp (b * h)) := h20
    _ ≤ Real.exp (-h * ((Fintype.card ι : ℝ) * t)) *
          Real.exp ((Fintype.card ι : ℝ) * f3 (b * h) (s2bar X μ / b ^ 2)) := by
        gcongr
    _ = _ := hfac

theorem theorem3_2_8 [IsProbabilityMeasure μ] {X : ι → Ω → ℝ} {b : ℝ} (hb : 0 < b)
    (h_indep : iIndepFun X μ) (hXm : ∀ i, Measurable (X i))
    (hX2 : ∀ i, MemLp (X i) 2 μ)
    (hXle : ∀ i, ∀ᵐ ω ∂μ, X i ω ≤ b)
    (hmean : ∀ i, μ[X i] = 0)
    {t : ℝ} (ht0 : 0 < t) (htb : t < b) (hs2 : 0 < s2bar X μ) :
    μ.real {ω | (Fintype.card ι : ℝ) * t ≤ sumX X ω} ≤
      (Real.exp (-t * h1fun b (s2bar X μ) t) * Rfun b (s2bar X μ) (h1fun b (s2bar X μ) t)) ^
        Fintype.card ι := by
  have hh1 : 0 < h1fun b (s2bar X μ) t := by
    unfold h1fun
    have hden1 : 0 < 1 - t / b := by
      have h : t / b < 1 := by rw [div_lt_one hb]; exact htb
      linarith
    have hnum0 : 0 < b * t / s2bar X μ := div_pos (mul_pos hb ht0) hs2
    have ht1 : 0 < t / b := div_pos ht0 hb
    have hlog : 0 < Real.log ((1 + b * t / s2bar X μ) / (1 - t / b)) := by
      apply Real.log_pos
      rw [lt_div_iff₀ hden1]
      linarith [hnum0, ht1]
    have hden : 0 < b + s2bar X μ / b := by
      have h : 0 < s2bar X μ / b := div_pos hs2 hb
      linarith
    exact div_pos hlog hden
  have h := theorem3_4_22 hb h_indep hXm hX2 hXle hmean (t := t) (h := h1fun b (s2bar X μ) t)
    hh1 ht0 htb
  have hfac : b ^ 2 / (b ^ 2 + s2bar X μ) * Real.exp (-(t + s2bar X μ / b) * h1fun b (s2bar X μ) t)
      + s2bar X μ / (b ^ 2 + s2bar X μ) * Real.exp ((b - t) * h1fun b (s2bar X μ) t)
      = Real.exp (-t * h1fun b (s2bar X μ) t) * Rfun b (s2bar X μ) (h1fun b (s2bar X μ) t) := by
    have e1 : Real.exp (-(t + s2bar X μ / b) * h1fun b (s2bar X μ) t)
        = Real.exp (-t * h1fun b (s2bar X μ) t)
          * Real.exp (-(s2bar X μ / b) * h1fun b (s2bar X μ) t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have e2 : Real.exp ((b - t) * h1fun b (s2bar X μ) t)
        = Real.exp (-t * h1fun b (s2bar X μ) t)
          * Real.exp (b * h1fun b (s2bar X μ) t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [e1, e2]
    unfold Rfun
    ring
  rwa [hfac] at h

theorem theorem3_2_9 [IsProbabilityMeasure μ] {X : ι → Ω → ℝ} {b : ℝ} (hb : 0 < b)
    (h_indep : iIndepFun X μ) (hXm : ∀ i, Measurable (X i))
    (hX2 : ∀ i, MemLp (X i) 2 μ)
    (hXle : ∀ i, ∀ᵐ ω ∂μ, X i ω ≤ b)
    (hmean : ∀ i, μ[X i] = 0)
    {t : ℝ} (ht0 : 0 < t) (htb : t < b) (hs2 : 0 < s2bar X μ) :
    μ.real {ω | (Fintype.card ι : ℝ) * t ≤ sumX X ω} ≤
      Real.exp (-((Fintype.card ι : ℝ) * s2bar X μ / b ^ 2) * bennettPhi (b * t / s2bar X μ)) := by
  set S := ∑ i, variance (X i) μ with hS
  have hSpos : 0 < S := by
    have hn : (0:ℝ) < (Fintype.card ι : ℝ) := card_pos
    have hsum : 0 < ∑ i, variance (X i) μ := by
      have h : 0 < (∑ i, variance (X i) μ) / (Fintype.card ι : ℝ) := by
        have h2 := hs2
        rw [s2bar] at h2
        exact h2
      have h3 := mul_pos h hn
      rwa [div_mul_cancel₀ _ hn.ne'] at h3
    rw [hS]
    exact hsum
  set hstar := Real.log (1 + b * (Fintype.card ι : ℝ) * t / S) / b with hhstar
  have hx1 : 1 < 1 + b * (Fintype.card ι : ℝ) * t / S := by
    have h1 : 0 < b * (Fintype.card ι : ℝ) * t / S :=
      div_pos (mul_pos (mul_pos hb card_pos) ht0) hSpos
    linarith
  have hxpos : 0 < 1 + b * (Fintype.card ι : ℝ) * t / S := by linarith
  have hhstar_pos : 0 < hstar := by
    rw [hhstar]
    exact div_pos (Real.log_pos hx1) hb
  have h20 := theorem3_mgf_product hb h_indep hXm hX2 hXle hmean (t := t) (h := hstar) hhstar_pos
  have hs2v : ∀ i, 0 ≤ variance (X i) μ := fun i => variance_nonneg _ _
  
  have hlin : ∀ i, f3 (b * hstar) (variance (X i) μ / b ^ 2)
      ≤ (Real.exp (b * hstar) - 1 - b * hstar) * (variance (X i) μ / b ^ 2) := by
    intro i
    exact f3_le_linear (mul_pos hb hhstar_pos) (div_nonneg (hs2v i) (sq_nonneg b))
  have hsum_v : ∑ i, variance (X i) μ / b ^ 2 = S / b ^ 2 := by
    rw [hS]
    rw [Finset.sum_div]
  have hlin_sum : ∏ i, (b ^ 2 / (b ^ 2 + variance (X i) μ) * Real.exp (-(variance (X i) μ / b) * hstar)
        + variance (X i) μ / (b ^ 2 + variance (X i) μ) * Real.exp (b * hstar))
      ≤ Real.exp ((Real.exp (b * hstar) - 1 - b * hstar) * (S / b ^ 2)) := by
    have hfi : ∀ i, (b ^ 2 / (b ^ 2 + variance (X i) μ) * Real.exp (-(variance (X i) μ / b) * hstar)
        + variance (X i) μ / (b ^ 2 + variance (X i) μ) * Real.exp (b * hstar))
        = Real.exp (f3 (b * hstar) (variance (X i) μ / b ^ 2)) := by
      intro i
      have hpos : 0 < f3arg (b * hstar) (variance (X i) μ / b ^ 2) :=
        f3arg_pos (mul_pos hb hhstar_pos) (div_nonneg (hs2v i) (sq_nonneg b))
      have hfg := Rfun_eq_f3arg (s2 := variance (X i) μ) (h := hstar) hb (hs2v i)
      have hR : Rfun b (variance (X i) μ) hstar
          = b ^ 2 / (b ^ 2 + variance (X i) μ) * Real.exp (-(variance (X i) μ / b) * hstar)
            + variance (X i) μ / (b ^ 2 + variance (X i) μ) * Real.exp (b * hstar) := rfl
      rw [← hR, ← hfg, f3, Real.exp_log hpos]
    simp only [hfi]
    rw [← Real.exp_sum]
    apply Real.exp_le_exp.mpr
    calc ∑ i, f3 (b * hstar) (variance (X i) μ / b ^ 2)
        ≤ ∑ i, (Real.exp (b * hstar) - 1 - b * hstar) * (variance (X i) μ / b ^ 2) :=
          Finset.sum_le_sum (fun i _ => hlin i)
      _ = (Real.exp (b * hstar) - 1 - b * hstar) * (S / b ^ 2) := by
          rw [← Finset.mul_sum, hsum_v]
  have hS_eq : S = (Fintype.card ι : ℝ) * s2bar X μ := by
    rw [hS, s2bar]
    have hn : (Fintype.card ι : ℝ) ≠ 0 := card_ne_zero
    field_simp
  have hargb : b * (Fintype.card ι : ℝ) * t / ((Fintype.card ι : ℝ) * s2bar X μ)
      = b * t / s2bar X μ := by
    have hn : (Fintype.card ι : ℝ) ≠ 0 := card_ne_zero
    have hsn : s2bar X μ ≠ 0 := hs2.ne'
    field_simp
  calc μ.real {ω | (Fintype.card ι : ℝ) * t ≤ sumX X ω}
      ≤ Real.exp (-hstar * ((Fintype.card ι : ℝ) * t)) *
          ∏ i, (b ^ 2 / (b ^ 2 + variance (X i) μ) * Real.exp (-(variance (X i) μ / b) * hstar)
                + variance (X i) μ / (b ^ 2 + variance (X i) μ) * Real.exp (b * hstar)) := h20
    _ ≤ Real.exp (-hstar * ((Fintype.card ι : ℝ) * t)) *
          Real.exp ((Real.exp (b * hstar) - 1 - b * hstar) * (S / b ^ 2)) := by gcongr
    _ = Real.exp (-hstar * ((Fintype.card ι : ℝ) * t) + (Real.exp (b * hstar) - 1 - b * hstar) * (S / b ^ 2)) := by
        rw [← Real.exp_add]
    _ = Real.exp (-(S / b ^ 2) * bennettPhi (b * (Fintype.card ι : ℝ) * t / S)) := by
        rw [bennett_min_eq hSpos hb hxpos hhstar]
    _ = Real.exp (-((Fintype.card ι : ℝ) * s2bar X μ / b ^ 2) * bennettPhi (b * t / s2bar X μ)) := by
        rw [hS_eq, hargb]

end

end Hoeffding

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Hoeffding

noncomputable section

def B1fun (b s2 t : ℝ) (n : ℕ) : ℝ :=
  (Real.exp (-t * h1fun b s2 t) * Rfun b s2 (h1fun b s2 t)) ^ n

def B2fun (b s2 t : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-((n : ℝ) * s2 / b ^ 2) * bennettPhi (b * t / s2))

def phiFromB (b s2 t : ℝ) : ℝ :=
  t * h1fun b s2 t - f3 (b * h1fun b s2 t) (s2 / b ^ 2)
    - (s2 / b ^ 2) * bennettPhi (b * t / s2)

lemma Rfun_pos' {b s2 t : ℝ} (hb : 0 < b) (hs2 : 0 < s2) :
    0 < Rfun b s2 t := by
  unfold Rfun
  have h1 : 0 < b ^ 2 / (b ^ 2 + s2) := by positivity
  have h2 : 0 < s2 / (b ^ 2 + s2) := by positivity
  have h3 : 0 ≤ b ^ 2 / (b ^ 2 + s2) * Real.exp (-(s2 / b) * t) :=
    mul_nonneg h1.le (Real.exp_pos _).le
  have h4 : 0 < s2 / (b ^ 2 + s2) * Real.exp (b * t) :=
    mul_pos h2 (Real.exp_pos _)
  linarith

lemma B1fun_pos {b s2 t : ℝ} (hb : 0 < b) (hs2 : 0 < s2) (n : ℕ) :
    0 < B1fun b s2 t n := by
  unfold B1fun
  exact pow_pos (mul_pos (Real.exp_pos _) (Rfun_pos' hb hs2)) n

lemma B2fun_pos {b s2 t : ℝ} (n : ℕ) : 0 < B2fun b s2 t n :=
  Real.exp_pos _

lemma log_Rfun_eq_f3 {b s2 t : ℝ} (hb : 0 < b) (hs2 : 0 ≤ s2) :
    Real.log (Rfun b s2 (h1fun b s2 t)) = f3 (b * h1fun b s2 t) (s2 / b ^ 2) := by
  rw [← Rfun_eq_f3arg (h := h1fun b s2 t) hb hs2]
  rfl

theorem log_B1fun {b s2 t : ℝ} (hb : 0 < b) (hs2 : 0 < s2) (n : ℕ) :
    Real.log (B1fun b s2 t n)
      = (n : ℝ) * (-t * h1fun b s2 t + f3 (b * h1fun b s2 t) (s2 / b ^ 2)) := by
  unfold B1fun
  rw [Real.log_pow]
  have hR : Rfun b s2 (h1fun b s2 t) ≠ 0 := ne_of_gt (Rfun_pos' hb hs2)
  rw [Real.log_mul (Real.exp_ne_zero _) hR, Real.log_exp, log_Rfun_eq_f3 hb hs2.le]

theorem log_B2fun {b s2 t : ℝ} (n : ℕ) :
    Real.log (B2fun b s2 t n)
      = -((n : ℝ) * s2 / b ^ 2) * bennettPhi (b * t / s2) := by
  unfold B2fun
  rw [Real.log_exp]

theorem log_B1B2_ratio {b s2 t : ℝ} (hb : 0 < b) (hs2 : 0 < s2) (n : ℕ) :
    Real.log (B1fun b s2 t n / B2fun b s2 t n) = -(n : ℝ) * phiFromB b s2 t := by
  rw [Real.log_div (ne_of_gt (B1fun_pos hb hs2 n)) (ne_of_gt (B2fun_pos n)),
    log_B1fun hb hs2 n, log_B2fun]
  unfold phiFromB
  ring

theorem B1B2_ratio_eq_exp {b s2 t : ℝ} (hb : 0 < b) (hs2 : 0 < s2) (n : ℕ) :
    B1fun b s2 t n / B2fun b s2 t n = Real.exp (-(n : ℝ) * phiFromB b s2 t) := by
  rw [← Real.exp_log (div_pos (B1fun_pos hb hs2 n) (B2fun_pos n))]
  congr 1
  exact log_B1B2_ratio hb hs2 n

end

end Hoeffding

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Hoeffding

noncomputable section

lemma exp_h1_mul {b s2 t : ℝ} (hb : 0 < b) (hs2 : 0 < s2) (ht0 : 0 < t) (htb : t < b) :
    Real.exp (h1fun b s2 t * (b + s2 / b)) = (1 + b * t / s2) / (1 - t / b) := by
  have hpos : 0 < (1 + b * t / s2) / (1 - t / b) := by
    apply div_pos
    · have : 0 < b * t / s2 := by positivity
      linarith
    · rw [sub_pos]; rw [div_lt_one hb]; exact htb
  unfold h1fun
  rw [show Real.log ((1 + b * t / s2) / (1 - t / b)) / (b + s2 / b) * (b + s2 / b)
      = Real.log ((1 + b * t / s2) / (1 - t / b)) by field_simp]
  exact Real.exp_log hpos

lemma f3arg_h1_eq {b s2 t : ℝ} (hb : 0 < b) (hs2 : 0 < s2) (ht0 : 0 < t) (htb : t < b) :
    f3arg (b * h1fun b s2 t) (s2 / b ^ 2)
      = Real.exp (b * h1fun b s2 t) / (1 + b * t / s2) := by
  have hbase := exp_h1_mul (b := b) (s2 := s2) (t := t) hb hs2 ht0 htb
  set c := b * h1fun b s2 t with hc
  set u := s2 / b ^ 2 with hu
  set lam := b * t / s2 with hlam
  set w := t / b with hw
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have hu1 : 0 < 1 + u := by linarith
  have hlam1 : 0 < 1 + lam := by rw [hlam]; positivity
  have harg : c * (1 + u) = h1fun b s2 t * (b + s2 / b) := by
    rw [hc, hu]; field_simp
  have hX : Real.exp (c * (1 + u)) = (1 + lam) / (1 - w) := by
    rw [harg, hlam, hw]
    exact hbase
  have hexpcu : Real.exp c * Real.exp (c * u) = Real.exp (c * (1 + u)) := by
    rw [← Real.exp_add, show c + c * u = c * (1 + u) by ring]
  have hneg : Real.exp (-(c * u)) = Real.exp c / Real.exp (c * (1 + u)) := by
    rw [Real.exp_neg,
      show Real.exp (c * u) = Real.exp (c * (1 + u)) / Real.exp c by
        rw [eq_div_iff (Real.exp_ne_zero c), mul_comm]
        exact hexpcu]
    field_simp
  have hneg' : Real.exp (-c * u) = Real.exp c * ((1 - w) / (1 + lam)) := by
    rw [show -c * u = -(c * u) by ring, hneg, hX]
    field_simp
  have huw : u * lam = w := by
    rw [hu, hlam, hw]; field_simp
  unfold f3arg
  rw [hneg']
  field_simp
  nlinarith [huw]

theorem f3_h1_closed {b s2 t : ℝ} (hb : 0 < b) (hs2 : 0 < s2) (ht0 : 0 < t) (htb : t < b) :
    f3 (b * h1fun b s2 t) (s2 / b ^ 2) = b * h1fun b s2 t - Real.log (1 + b * t / s2) := by
  have hlam : 0 < 1 + b * t / s2 := by positivity
  unfold f3
  rw [f3arg_h1_eq hb hs2 ht0 htb,
    Real.log_div (Real.exp_ne_zero _) (ne_of_gt hlam), Real.log_exp]

theorem log_Rfun_h1 {b s2 t : ℝ} (hb : 0 < b) (hs2 : 0 < s2) (ht0 : 0 < t) (htb : t < b) :
    Real.log (Rfun b s2 (h1fun b s2 t)) = b * h1fun b s2 t - Real.log (1 + b * t / s2) := by
  rw [log_Rfun_eq_f3 hb hs2.le, f3_h1_closed hb hs2 ht0 htb]

theorem log_B1fun' {b s2 t : ℝ} (hb : 0 < b) (hs2 : 0 < s2) (ht0 : 0 < t) (htb : t < b)
    (n : ℕ) :
    Real.log (B1fun b s2 t n)
      = (n : ℝ) * ((b - t) * h1fun b s2 t - Real.log (1 + b * t / s2)) := by
  rw [log_B1fun hb hs2 n, f3_h1_closed hb hs2 ht0 htb]
  ring

end

end Hoeffding

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Hoeffding

noncomputable section

def vfun (b s2 t : ℝ) : ℝ := b * t / (b * t + s2)

def wfun (b t : ℝ) : ℝ := t / b

def rhofun (x : ℝ) : ℝ := x⁻¹ ^ 2 * ((1 - x) * Real.log (1 - x) + x - x ^ 2 / 2)

def phifunVW (v w : ℝ) : ℝ := w * (rhofun v + rhofun w) / (v⁻¹ + w⁻¹ - 1)

def phifun (b s2 t : ℝ) : ℝ := phifunVW (vfun b s2 t) (wfun b t)

lemma log_one_sub_lt {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Real.log (1 - x) < -x - x ^ 2 / 2 := by
  have h1x : 0 < 1 - x := by linarith
  have h := Real.lt_log_one_add_of_pos (x := x / (1 - x)) (by positivity)
  have h1x' : (1 : ℝ) - x ≠ 0 := ne_of_gt h1x
  have h2x : (2 : ℝ) - x ≠ 0 := by linarith
  have harg : 1 + x / (1 - x) = 1 / (1 - x) := by
    field_simp
    ring
  have h1 : (2 : ℝ) * (x / (1 - x)) / (x / (1 - x) + 2) = 2 * x / (2 - x) := by
    field_simp
    ring
  rw [harg, Real.log_div one_ne_zero (ne_of_gt h1x), Real.log_one, zero_sub, h1] at h
  have h2 : x + x ^ 2 / 2 ≤ 2 * x / (2 - x) := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  linarith

theorem rhofun_lt_half {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : rhofun x < x / 2 := by
  have h1x : 0 < 1 - x := by linarith
  have hlog := log_one_sub_lt hx0 hx1
  have hmul : (1 - x) * Real.log (1 - x) < (1 - x) * (-x - x ^ 2 / 2) :=
    mul_lt_mul_of_pos_left hlog h1x
  have h2 : (1 - x) * Real.log (1 - x) + x - x ^ 2 / 2 < x ^ 3 / 2 := by
    have h3 : (1 - x) * (-x - x ^ 2 / 2) + x - x ^ 2 / 2 = x ^ 3 / 2 := by ring
    linarith
  unfold rhofun
  have hinv2 : 0 < x⁻¹ ^ 2 := by positivity
  calc x⁻¹ ^ 2 * ((1 - x) * Real.log (1 - x) + x - x ^ 2 / 2)
      < x⁻¹ ^ 2 * (x ^ 3 / 2) := mul_lt_mul_of_pos_left h2 hinv2
    _ = x / 2 := by
        field_simp

lemma vfun_pos {b s2 t : ℝ} (hb : 0 < b) (hs2 : 0 < s2) (ht0 : 0 < t) : 0 < vfun b s2 t := by
  unfold vfun; positivity

lemma vfun_lt_one {b s2 t : ℝ} (hb : 0 < b) (hs2 : 0 < s2) (ht0 : 0 < t) :
    vfun b s2 t < 1 := by
  unfold vfun
  rw [div_lt_one (by positivity)]
  linarith

lemma vfun_lt {b s2 t : ℝ} (hb : 0 < b) (hs2 : 0 < s2) (ht0 : 0 < t) :
    vfun b s2 t < b * t / s2 := by
  unfold vfun
  rw [div_lt_div_iff₀ (by positivity) hs2]
  have hbt : 0 < b * t := by positivity
  nlinarith [mul_pos hbt hbt]

lemma wfun_eq {b t : ℝ} : wfun b t = t / b := rfl

lemma wfun_pos {b t : ℝ} (hb : 0 < b) (ht0 : 0 < t) : 0 < wfun b t := by
  unfold wfun; positivity

lemma wfun_lt_one {b t : ℝ} (hb : 0 < b) (htb : t < b) : wfun b t < 1 := by
  unfold wfun
  rw [div_lt_one hb]
  exact htb

lemma phifun_denom {b s2 t : ℝ} (hb : 0 < b) (hs2 : 0 < s2) (ht0 : 0 < t) :
    (vfun b s2 t)⁻¹ + (wfun b t)⁻¹ - 1 = (b ^ 2 + s2) / (b * t) := by
  unfold vfun wfun
  have hbt : b * t ≠ 0 := by positivity
  have hbne : b ≠ 0 := ne_of_gt hb
  field_simp
  ring

lemma phifun_eq {b s2 t : ℝ} (hb : 0 < b) (hs2 : 0 < s2) (ht0 : 0 < t) :
    phifun b s2 t = t ^ 2 / (b ^ 2 + s2) * (rhofun (vfun b s2 t) + rhofun (wfun b t)) := by
  unfold phifun phifunVW
  rw [phifun_denom hb hs2 ht0]
  unfold vfun wfun
  have hbt : b * t ≠ 0 := by positivity
  have hd : b ^ 2 + s2 ≠ 0 := by positivity
  field_simp

theorem phifun_lt {b s2 t : ℝ} (hb : 0 < b) (hs2 : 0 < s2) (ht0 : 0 < t) (htb : t < b) :
    phifun b s2 t < t ^ 3 / (2 * b * s2) := by
  have hv0 := vfun_pos hb hs2 ht0
  have hv1 := vfun_lt_one hb hs2 ht0
  have hw0 := wfun_pos hb ht0
  have hw1 := wfun_lt_one hb htb
  have hρv := rhofun_lt_half hv0 hv1
  have hρw := rhofun_lt_half hw0 hw1
  have hsum : rhofun (vfun b s2 t) + rhofun (wfun b t)
      < (b * t / s2) / 2 + (t / b) / 2 := by
    have h1 : rhofun (vfun b s2 t) < (b * t / s2) / 2 := by
      have := rhofun_lt_half hv0 hv1
      have hvlt := vfun_lt hb hs2 ht0
      linarith
    have h2 : rhofun (wfun b t) < (t / b) / 2 := by
      have := rhofun_lt_half hw0 hw1
      have : wfun b t = t / b := rfl
      linarith
    linarith
  have hd : 0 < b ^ 2 + s2 := by positivity
  have hcoef : 0 < t ^ 2 / (b ^ 2 + s2) := by positivity
  rw [phifun_eq hb hs2 ht0]
  have hb2 : b ^ 2 + s2 ≠ 0 := by positivity
  calc t ^ 2 / (b ^ 2 + s2) * (rhofun (vfun b s2 t) + rhofun (wfun b t))
      < t ^ 2 / (b ^ 2 + s2) * ((b * t / s2) / 2 + (t / b) / 2) := by
        exact mul_lt_mul_of_pos_left hsum hcoef
    _ = t ^ 3 / (2 * b * s2) := by
        field_simp

theorem ratio_gt {b s2 t : ℝ} (hb : 0 < b) (hs2 : 0 < s2) (ht0 : 0 < t) (htb : t < b)
    {n : ℕ} (hn : 0 < (n : ℝ)) :
    Real.exp (-(n : ℝ) * (t ^ 3 / (2 * b * s2)))
      < Real.exp (-(n : ℝ) * phifun b s2 t) := by
  apply Real.exp_lt_exp.mpr
  have h := phifun_lt hb hs2 ht0 htb
  nlinarith [mul_lt_mul_of_pos_left h hn]

end

end Hoeffding

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Hoeffding

noncomputable section

lemma h1_relation {b s2 t : ℝ} (hb : 0 < b) (hs2 : 0 < s2) (ht0 : 0 < t) (htb : t < b) :
    b * h1fun b s2 t * (1 + s2 / b ^ 2)
      = Real.log (1 + b * t / s2) - Real.log (1 - t / b) := by
  have hlam : 0 < 1 + b * t / s2 := by positivity
  have hw1 : 0 < 1 - t / b := by
    rw [sub_pos]; rw [div_lt_one hb]; exact htb
  have h := congrArg Real.log (exp_h1_mul hb hs2 ht0 htb)
  rw [Real.log_exp, Real.log_div (ne_of_gt hlam) (ne_of_gt hw1)] at h
  
  have harg : b * h1fun b s2 t * (1 + s2 / b ^ 2) = h1fun b s2 t * (b + s2 / b) := by
    field_simp
  rw [harg]
  exact h

theorem phiFromB_eq_phifun {b s2 t : ℝ} (hb : 0 < b) (hs2 : 0 < s2) (ht0 : 0 < t)
    (htb : t < b) : phiFromB b s2 t = phifun b s2 t := by
  set lam := b * t / s2 with hl
  set u := s2 / b ^ 2 with hu
  set w := t / b with hw
  set L1 := Real.log (1 + lam) with hL1
  set L2 := Real.log (1 - w) with hL2
  have hlam0 : 0 < lam := by rw [hl]; positivity
  have hu0 : 0 < u := by rw [hu]; positivity
  have hw0 : 0 < w := by rw [hw]; positivity
  have hw1 : w < 1 := by rw [hw]; rw [div_lt_one hb]; exact htb
  have h1w : 0 < 1 - w := by linarith
  have h1lam : 0 < 1 + lam := by linarith
  have huw : u * lam = w := by rw [hu, hl, hw]; field_simp
  
  have hrel := h1_relation hb hs2 ht0 htb
  rw [← hu, ← hl, ← hw] at hrel
  
  have hL : phiFromB b s2 t
      = (w - 1) * (L1 - L2) / (1 + u) + L1 * (1 - u * (1 + lam)) + w := by
    have ht1 : t * h1fun b s2 t = w * (b * h1fun b s2 t) := by
      rw [hw]; field_simp
    have hc1 : b * h1fun b s2 t = (L1 - L2) / (1 + u) := by
      rw [eq_div_iff (ne_of_gt (by positivity : (0:ℝ) < 1 + u))]
      exact hrel
    unfold phiFromB
    rw [f3_h1_closed hb hs2 ht0 htb]
    rw [show Real.log (1 + b * t / s2) = L1 by rw [← hl, ← hL1]]
    rw [ht1, hc1, show b * t / s2 = lam from hl.symm, show s2 / b ^ 2 = u from hu.symm,
      show w = u * lam from huw.symm]
    unfold bennettPhi
    rw [← hL1]
    field_simp
    ring
  
  have hrv : rhofun (vfun b s2 t) = -(1 + lam) / lam ^ 2 * L1 + (1 + lam) / lam - 1 / 2 := by
    have hv : vfun b s2 t = lam / (1 + lam) := by
      rw [hl, vfun]; field_simp; ring
    have h1v : 1 - lam / (1 + lam) = 1 / (1 + lam) := by field_simp; ring
    unfold rhofun
    rw [hv, h1v, Real.log_div one_ne_zero (ne_of_gt h1lam), Real.log_one]
    rw [← hL1]
    field_simp
    ring
  have hrw : rhofun (wfun b t) = ((1 - w) * L2 + w - w ^ 2 / 2) / w ^ 2 := by
    unfold rhofun wfun
    rw [← hw, ← hL2]
    field_simp
  have hR : phifun b s2 t
      = w ^ 2 / (1 + u) * ((-(1 + lam) / lam ^ 2 * L1 + (1 + lam) / lam - 1 / 2)
          + ((1 - w) * L2 + w - w ^ 2 / 2) / w ^ 2) := by
    rw [phifun_eq hb hs2 ht0, hrv, hrw]
    congr 1
    rw [hw, hu]
    field_simp
  rw [hL, hR, show w = u * lam from huw.symm]
  field_simp
  ring

theorem B1B2_ratio_eq_exp_phi {b s2 t : ℝ} (hb : 0 < b) (hs2 : 0 < s2) (ht0 : 0 < t)
    (htb : t < b) (n : ℕ) :
    B1fun b s2 t n / B2fun b s2 t n = Real.exp (-(n : ℝ) * phifun b s2 t) := by
  rw [B1B2_ratio_eq_exp hb hs2 n, phiFromB_eq_phifun hb hs2 ht0 htb]

end

end Hoeffding

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Hoeffding

abbrev ΩY (N n : ℕ) := Fin n → Fin N

abbrev ΩX (N n : ℕ) := Fin n ↪ Fin N

instance instMeasurableSpaceEmbedding (α β : Type*) [MeasurableSpace β] :
    MeasurableSpace (α ↪ β) := ⊤

instance instMeasurableSingletonClassEmbedding (α β : Type*) [MeasurableSpace β] :
    MeasurableSingletonClass (α ↪ β) := ⟨fun _ => trivial⟩

noncomputable def unif (Ω : Type*) [Fintype Ω] [MeasurableSpace Ω] : Measure Ω :=
  ((Fintype.card Ω : ℝ≥0∞))⁻¹ • Measure.count

instance instIsProbabilityMeasureUnif (Ω : Type*) [Fintype Ω] [Nonempty Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] : IsProbabilityMeasure (unif Ω) := by
  refine ⟨?_⟩
  have h0 : (Fintype.card Ω : ℝ≥0∞) ≠ 0 := by
    simp [Fintype.card_ne_zero]
  have ht : (Fintype.card Ω : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  simp only [unif, Measure.smul_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card]
  exact ENNReal.inv_mul_cancel h0 ht

theorem integral_unif (Ω : Type*) [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (f : Ω → ℝ) :
    ∫ ω, f ω ∂(unif Ω) = ((Fintype.card Ω : ℝ))⁻¹ * ∑ ω, f ω := by
  have ht : (Fintype.card Ω : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  rw [unif, integral_smul_measure, integral_count, smul_eq_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast]

theorem integral_unif' (Ω : Type*) [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (f : Ω → ℝ) :
    ∫ ω, f ω ∂(unif Ω) = (∑ ω, f ω) / (Fintype.card Ω : ℝ) := by
  rw [integral_unif, div_eq_inv_mul]

section Pop

variable {N : ℕ}

noncomputable def popMean (C : Fin N → ℝ) : ℝ := (∑ i, C i) / (N : ℝ)

noncomputable def popVar (C : Fin N → ℝ) : ℝ := (∑ i, (C i - popMean C) ^ 2) / (N : ℝ)

@[simp] lemma popMean_apply (C : Fin N → ℝ) : popMean C = (∑ i, C i) / (N : ℝ) := rfl

@[simp] lemma popVar_apply (C : Fin N → ℝ) :
    popVar C = (∑ i, (C i - popMean C) ^ 2) / (N : ℝ) := rfl

lemma popVar_nonneg (C : Fin N → ℝ) : 0 ≤ popVar C :=
  div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg N)

lemma sum_sub_popMean (hN : 0 < N) (C : Fin N → ℝ) : ∑ i, (C i - popMean C) = 0 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
  rw [popMean_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

lemma popVar_eq (hN : 0 < N) (C : Fin N → ℝ) :
    popVar C = (∑ i, (C i) ^ 2) / (N : ℝ) - (popMean C) ^ 2 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
  have hterm : ∀ i, (C i - popMean C) ^ 2
      = (C i) ^ 2 - 2 * popMean C * C i + (popMean C) ^ 2 := fun i => by ring
  rw [popVar_apply, Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, popMean_apply]
  field_simp
  ring

end Pop

section Sample

variable {N : ℕ}

def Y (C : Fin N → ℝ) {n : ℕ} (i : Fin n) (ω : ΩY N n) : ℝ := C (ω i)

def X (C : Fin N → ℝ) {n : ℕ} (i : Fin n) (ω : ΩX N n) : ℝ := C (ω i)

@[simp] lemma Y_apply (C : Fin N → ℝ) {n : ℕ} (i : Fin n) (ω : ΩY N n) :
    Y C i ω = C (ω i) := rfl

@[simp] lemma X_apply (C : Fin N → ℝ) {n : ℕ} (i : Fin n) (ω : ΩX N n) :
    X C i ω = C (ω i) := rfl

lemma sumX_Y (C : Fin N → ℝ) {n : ℕ} (ω : ΩY N n) :
    sumX (Y C) ω = ∑ i, C (ω i) := rfl

lemma sumX_X (C : Fin N → ℝ) {n : ℕ} (ω : ΩX N n) :
    sumX (X C) ω = ∑ i, C (ω i) := rfl

end Sample

section Mgf

variable {N : ℕ}

theorem mgf_withReplacement (C : Fin N → ℝ) (n : ℕ) (h : ℝ) :
    ∫ ω : ΩY N n, Real.exp (h * ∑ i, C (ω i)) ∂(unif (ΩY N n))
      = (∫ j : Fin N, Real.exp (h * C j) ∂(unif (Fin N))) ^ n := by
  have hexp : ∀ ω : ΩY N n,
      Real.exp (h * ∑ i, C (ω i)) = ∏ i, Real.exp (h * C (ω i)) := by
    intro ω
    rw [← Real.exp_sum, Finset.mul_sum]
  rw [integral_unif, integral_unif]
  simp only [hexp]
  have hsum : (∑ ω : ΩY N n, ∏ i, Real.exp (h * C (ω i)))
      = (∑ j : Fin N, Real.exp (h * C j)) ^ n := by
    rw [Finset.sum_pow' (Finset.univ : Finset (Fin N)) (fun j => Real.exp (h * C j)) n]
    simp
  rw [hsum]
  have hcard : (Fintype.card (ΩY N n) : ℝ) = (Fintype.card (Fin N) : ℝ) ^ n := by
    simp [ΩY]
  rw [hcard, ← inv_pow, ← mul_pow]

end Mgf

section Mean

variable {N : ℕ}

theorem sum_comp_apply (f : Fin N → ℝ) {n : ℕ} (i : Fin n) :
    ∑ ω : ΩY N n, f (ω i) = (N : ℝ) ^ (n - 1) * ∑ j, f j := by
  classical
  have h := Finset.sum_prod_piFinset (ι := Fin n) (κ := Fin N)
    (s := (Finset.univ : Finset (Fin N))) (g := fun m j => if m = i then f j else (1 : ℝ))
  rw [Fintype.piFinset_univ] at h
  have hleft : ∀ ω : ΩY N n, (∏ m, (if m = i then f (ω m) else (1 : ℝ))) = f (ω i) := by
    intro ω
    rw [Finset.prod_eq_single i]
    · simp
    · intro m _ hm; simp [hm]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hright : (∏ m : Fin n, (∑ j : Fin N, (if m = i then f j else (1 : ℝ))))
      = (N : ℝ) ^ (n - 1) * ∑ j, f j := by
    have hB : ∀ m : Fin n, m ≠ i →
        (∑ j : Fin N, (if m = i then f j else (1 : ℝ))) = (N : ℝ) := by
      intro m hm
      have h1 : ∀ j : Fin N, (if m = i then f j else (1 : ℝ)) = 1 := fun j => by simp [hm]
      rw [Finset.sum_congr rfl (fun j _ => h1 j)]
      simp
    have hAi : (∑ j : Fin N, (if i = i then f j else (1 : ℝ))) = ∑ j, f j := by simp
    rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin n))
      (fun m => ∑ j : Fin N, (if m = i then f j else (1 : ℝ))) (Finset.mem_univ i)]
    rw [hAi]
    rw [Finset.prod_congr rfl (fun m hm => hB m (by simpa using hm)), Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    ring
  calc ∑ ω : ΩY N n, f (ω i)
      = ∑ ω : ΩY N n, ∏ m, (if m = i then f (ω m) else (1 : ℝ)) :=
        Finset.sum_congr rfl (fun ω _ => (hleft ω).symm)
    _ = (N : ℝ) ^ (n - 1) * ∑ j, f j := by rw [h, hright]

theorem integral_sumY (C : Fin N → ℝ) (n : ℕ) (hN : 0 < N) :
    ∫ ω : ΩY N n, ∑ i, C (ω i) ∂(unif (ΩY N n)) = (n : ℝ) * popMean C := by
  classical
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
  rw [integral_unif, Finset.sum_comm,
    Finset.sum_congr rfl (fun i _ => sum_comp_apply C i), Finset.sum_const]
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hcard : (Fintype.card (ΩY N n) : ℝ) = (N : ℝ) ^ n := by simp [ΩY]
  have hn1 : n = (n - 1) + 1 := by omega
  have hpow : (N : ℝ) ^ n = (N : ℝ) ^ (n - 1) * N := by
    conv_lhs => rw [hn1]
    rw [pow_succ]
  rw [hcard, popMean_apply, hpow]
  field_simp

end Mean

section Theorem4

variable {N : ℕ}

structure SymmAverage (f : ℝ → ℝ) (n : ℕ) where
  
  ι : Type
  [instFintype : Fintype ι]
  [instNonempty : Nonempty ι]
  
  p : ι → ℝ
  
  L : ι → (Fin n → ℝ) → ℝ
  
  gstar : (Fin n → ℝ) → ℝ
  
  hp_nonneg : ∀ i, 0 ≤ p i
  
  hp_sum : ∑ i, p i = 1
  
  hmean : ∀ x : Fin n → ℝ, ∑ i, p i * L i x = ∑ k, x k
  
  hgstar : ∀ x : Fin n → ℝ, gstar x = ∑ i, p i * f (L i x)

attribute [instance] SymmAverage.instFintype SymmAverage.instNonempty

theorem symm_average_ge {f : ℝ → ℝ} {n : ℕ} (S : SymmAverage f n)
    (hf : ConvexOn ℝ Set.univ f) (x : Fin n → ℝ) :
    f (∑ k, x k) ≤ S.gstar x := by
  rw [S.hgstar x, ← S.hmean x]
  exact jensen_convex (s := Finset.univ) hf (fun i _ => S.hp_nonneg i) S.hp_sum
    (fun i _ => Set.mem_univ _)

theorem theorem4_of_symmAverage (C : Fin N → ℝ) {n : ℕ} {f : ℝ → ℝ}
    (S : SymmAverage f n) (hf : ConvexOn ℝ Set.univ f)
    (hE : ∫ ω : ΩX N n, S.gstar (fun i => C (ω i)) ∂(unif (ΩX N n))
        = ∫ ω : ΩY N n, f (∑ i, C (ω i)) ∂(unif (ΩY N n))) :
    ∫ ω : ΩX N n, f (∑ i, C (ω i)) ∂(unif (ΩX N n))
      ≤ ∫ ω : ΩY N n, f (∑ i, C (ω i)) ∂(unif (ΩY N n)) := by
  rw [← hE, integral_unif, integral_unif]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) (by positivity)
  intro ω _
  exact symm_average_ge S hf (fun i => C (ω i))

theorem exp_convex_order_of_symmAverage (C : Fin N → ℝ) {n : ℕ} (h : ℝ)
    (S : SymmAverage (fun x => Real.exp (h * x)) n)
    (hE : ∫ ω : ΩX N n, S.gstar (fun i => C (ω i)) ∂(unif (ΩX N n))
        = ∫ ω : ΩY N n, Real.exp (h * ∑ i, C (ω i)) ∂(unif (ΩY N n))) :
    ∫ ω : ΩX N n, Real.exp (h * ∑ i, C (ω i)) ∂(unif (ΩX N n))
      ≤ ∫ ω : ΩY N n, Real.exp (h * ∑ i, C (ω i)) ∂(unif (ΩY N n)) := by
  have hconv : ConvexOn ℝ Set.univ (fun x : ℝ => Real.exp (h * x)) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    have h1 := convexOn_exp.2 (Set.mem_univ (h * x)) (Set.mem_univ (h * y)) ha hb hab
    have harg : a • (h * x) + b • (h * y) = h * (a • x + b • y) := by
      simp only [smul_eq_mul]; ring
    show Real.exp (h * (a • x + b • y)) ≤
      a • Real.exp (h * x) + b • Real.exp (h * y)
    rw [← harg]
    simpa only [smul_eq_mul] using h1
  exact theorem4_of_symmAverage C S hconv hE

end Theorem4

section Eg

variable {N : ℕ}

theorem card_ΩX (N n : ℕ) : Fintype.card (ΩX N n) = N.descFactorial n := by
  change Fintype.card (Fin n ↪ Fin N) = N.descFactorial n
  rw [Fintype.card_embedding_eq]
  simp

theorem card_ΩY (N n : ℕ) : Fintype.card (ΩY N n) = N ^ n := by
  simp [ΩY]

theorem Eg_X (C : Fin N → ℝ) {n : ℕ} (g : (Fin n → ℝ) → ℝ) :
    ∫ ω : ΩX N n, g (fun i => C (ω i)) ∂(unif (ΩX N n))
      = (∑ ω : ΩX N n, g (fun i => C (ω i))) / (N.descFactorial n : ℝ) := by
  rw [integral_unif', card_ΩX]

theorem Eg_Y (C : Fin N → ℝ) {n : ℕ} (g : (Fin n → ℝ) → ℝ) :
    ∫ ω : ΩY N n, g (fun i => C (ω i)) ∂(unif (ΩY N n))
      = (∑ ω : ΩY N n, g (fun i => C (ω i))) / (N : ℝ) ^ n := by
  rw [integral_unif', card_ΩY, Nat.cast_pow]

end Eg

end Hoeffding

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Hoeffding

noncomputable section

variable {N : ℕ}

lemma convex_pair_le {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) (x y : ℝ) :
    f (x + y) ≤ (f (2 * x) + f (2 * y)) / 2 := by
  have h : f ((1 / 2 : ℝ) • (2 * x) + (1 / 2 : ℝ) • (2 * y))
      ≤ (1 / 2 : ℝ) • f (2 * x) + (1 / 2 : ℝ) • f (2 * y) :=
    hf.2 (Set.mem_univ _) (Set.mem_univ _) (by norm_num) (by norm_num) (by norm_num)
  have harg : (1 / 2 : ℝ) • (2 * x) + (1 / 2 : ℝ) • (2 * y) = x + y := by
    simp only [smul_eq_mul]; ring
  rw [harg] at h
  rw [show (1 / 2 : ℝ) • f (2 * x) + (1 / 2 : ℝ) • f (2 * y)
      = (f (2 * x) + f (2 * y)) / 2 by
    simp only [smul_eq_mul]; ring] at h
  exact h

def EX2 (C : Fin N → ℝ) (f : ℝ → ℝ) : ℝ :=
  (∑ i, ∑ j ∈ Finset.univ.erase i, f (C i + C j)) / ((N : ℝ) * ((N : ℝ) - 1))

def EY2 (C : Fin N → ℝ) (f : ℝ → ℝ) : ℝ :=
  (∑ i, ∑ j, f (C i + C j)) / ((N : ℝ) ^ 2)

lemma sum_pair_split (C : Fin N → ℝ) (f : ℝ → ℝ) :
    (∑ i, ∑ j, f (C i + C j))
      = (∑ i, ∑ j ∈ Finset.univ.erase i, f (C i + C j)) + ∑ i, f (C i + C i) := by
  have h : ∀ i : Fin N, ∑ j, f (C i + C j)
      = (∑ j ∈ Finset.univ.erase i, f (C i + C j)) + f (C i + C i) := by
    intro i
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  simp only [h]
  rw [Finset.sum_add_distrib]

lemma sum_offdiag_le {C : Fin N → ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hN : 1 ≤ N) :
    (∑ i, ∑ j ∈ Finset.univ.erase i, f (C i + C j))
      ≤ ((N : ℝ) - 1) * ∑ i, f (2 * C i) := by
  
  have hterm : ∀ i, ∑ j ∈ Finset.univ.erase i, f (C i + C j)
      ≤ ∑ j ∈ Finset.univ.erase i, (f (2 * C i) + f (2 * C j)) / 2 := by
    intro i
    apply Finset.sum_le_sum
    intro j _
    exact convex_pair_le hf (C i) (C j)
  have hsum : (∑ i, ∑ j ∈ Finset.univ.erase i, f (C i + C j))
      ≤ ∑ i, ∑ j ∈ Finset.univ.erase i, (f (2 * C i) + f (2 * C j)) / 2 :=
    Finset.sum_le_sum fun i _ => hterm i
  
  have hcalc : ∑ i, ∑ j ∈ Finset.univ.erase i, (f (2 * C i) + f (2 * C j)) / 2
      = ((N : ℝ) - 1) * ∑ i, f (2 * C i) := by
    have hcard : ∀ i : Fin N, (Finset.univ.erase i).card = N - 1 := by
      intro i
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    have hinner : ∀ i : Fin N, ∑ j ∈ Finset.univ.erase i, (f (2 * C i) + f (2 * C j)) / 2
        = ((N : ℝ) - 1) / 2 * f (2 * C i) + 1 / 2 * (∑ j, f (2 * C j) - f (2 * C i)) := by
      intro i
      rw [← Finset.sum_div]
      rw [Finset.sum_add_distrib]
      rw [Finset.sum_const, hcard i, nsmul_eq_mul]
      have hsub : ∑ j ∈ Finset.univ.erase i, f (2 * C j) = (∑ j, f (2 * C j)) - f (2 * C i) := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
        ring
      rw [hsub]
      rw [Nat.cast_sub hN]
      field_simp
      ring
    calc ∑ i, ∑ j ∈ Finset.univ.erase i, (f (2 * C i) + f (2 * C j)) / 2
        = ∑ i, (((N : ℝ) - 1) / 2 * f (2 * C i) + 1 / 2 * ((∑ j, f (2 * C j)) - f (2 * C i))) := by
          exact Finset.sum_congr rfl fun i _ => hinner i
      _ = ((N : ℝ) - 1) * ∑ i, f (2 * C i) := by
          rw [Finset.sum_add_distrib]
          rw [← Finset.mul_sum, ← Finset.mul_sum]
          rw [Finset.sum_sub_distrib]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  linarith [hsum, hcalc]

theorem theorem4_two {C : Fin N → ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hN : 1 < N) : EX2 C f ≤ EY2 C f := by
  have hNpos : (0:ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_of_lt hN))
  have hN1 : (0:ℝ) < (N : ℝ) - 1 := by
    have : (1:ℕ) < N := hN
    have : (1:ℝ) < (N : ℝ) := by exact_mod_cast hN
    linarith
  have hN2 : (0:ℝ) < (N : ℝ) ^ 2 := by positivity
  set A := ∑ i, ∑ j ∈ Finset.univ.erase i, f (C i + C j) with hA
  set D := ∑ i, f (C i + C i) with hD
  have hsplit : (∑ i, ∑ j, f (C i + C j)) = A + D := sum_pair_split C f
  have hpair : A ≤ ((N : ℝ) - 1) * ∑ i, f (2 * C i) := sum_offdiag_le hf (le_of_lt hN)
  have hD2 : D = ∑ i, f (2 * C i) := by
    rw [hD]
    exact Finset.sum_congr rfl fun i _ => by rw [show C i + C i = 2 * C i by ring]
  unfold EX2 EY2
  rw [hsplit]
  rw [div_le_div_iff₀ (by positivity) hN2]
  
  have hkey : A ≤ ((N : ℝ) - 1) * D := by
    rw [hD2]; exact hpair
  have hNd : (0:ℝ) ≤ (N : ℝ) - 1 := hN1.le
  nlinarith [hkey, hNpos, hNd]

end

end Hoeffding

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Hoeffding

noncomputable section

variable {N : ℕ}

def embTwoEquiv (N : ℕ) : (Fin 2 ↪ Fin N) ≃ {p : Fin N × Fin N // p.1 ≠ p.2} where
  toFun e := ⟨(e 0, e 1), by
    intro h
    have h' : (0 : Fin 2) = 1 := e.injective h
    exact absurd h' (by decide)⟩
  invFun p := ⟨fun k => if k = 0 then p.1.1 else p.1.2, by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
    · exact p.2 hab
    · exact p.2 hab.symm⟩
  left_inv e := by
    ext k
    fin_cases k <;> simp
  right_inv p := by
    ext <;> simp

theorem sum_Y_two (h : Fin N → Fin N → ℝ) :
    (∑ ω : ΩY N 2, h (ω 0) (ω 1)) = ∑ i, ∑ j, h i j := by
  calc (∑ ω : ΩY N 2, h (ω 0) (ω 1))
      = ∑ p : Fin N × Fin N, h p.1 p.2 :=
        Fintype.sum_equiv (piFinTwoEquiv (Fin N))
          (fun ω : ΩY N 2 => h (ω 0) (ω 1)) (fun p : Fin N × Fin N => h p.1 p.2)
          (fun ω => by simp [piFinTwoEquiv])
    _ = ∑ i, ∑ j, h i j := by
        simpa using Fintype.sum_prod_type (fun p : Fin N × Fin N => h p.1 p.2)

theorem sum_X_two (h : Fin N → Fin N → ℝ) :
    (∑ ω : ΩX N 2, h (ω 0) (ω 1))
      = ∑ i, ∑ j ∈ Finset.univ.erase i, h i j := by
  rw [show (∑ ω : ΩX N 2, h (ω 0) (ω 1))
      = ∑ p : {p : Fin N × Fin N // p.1 ≠ p.2}, h p.1.1 p.1.2 from ?_]
  · 
    rw [show (∑ p : {p : Fin N × Fin N // p.1 ≠ p.2}, h p.1.1 p.1.2)
        = ∑ x : Σ i : Fin N, {j : Fin N // j ≠ i}, h x.1 x.2.1 from ?_]
    · rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_subtype (s := Finset.univ.erase i)
        (f := fun j => h i j) (fun j => by simp)]
    · 
      exact Fintype.sum_equiv
        (e := { toFun := fun p => ⟨p.1.1, ⟨p.1.2, fun hh => p.2 hh.symm⟩⟩
                invFun := fun x => ⟨(x.1, x.2.1), fun hh => x.2.2 hh.symm⟩
                left_inv := fun p => by simp
                right_inv := fun x => by simp })
        _ _ (fun p => by simp)
  · refine Fintype.sum_equiv (embTwoEquiv N)
      (fun ω : ΩX N 2 => h (ω 0) (ω 1)) (fun p : {p : Fin N × Fin N // p.1 ≠ p.2} =>
        h p.1.1 p.1.2) ?_
    intro ω
    simp [embTwoEquiv]

theorem integral_X2 (C : Fin N → ℝ) (f : ℝ → ℝ) (hN : 1 ≤ N) :
    ∫ ω : ΩX N 2, f (C (ω 0) + C (ω 1)) ∂(unif (ΩX N 2)) = EX2 C f := by
  rw [integral_unif]
  have hsum : (∑ ω : ΩX N 2, f (C (ω 0) + C (ω 1)))
      = ∑ i, ∑ j ∈ Finset.univ.erase i, f (C i + C j) :=
    sum_X_two (N := N) (h := fun i j => f (C i + C j))
  rw [hsum]
  have hcard : (Fintype.card (ΩX N 2) : ℝ) = (N : ℝ) * ((N : ℝ) - 1) := by
    rw [Fintype.card_embedding_eq]
    simp only [Fintype.card_fin]
    have h2 : N.descFactorial 2 = N * (N - 1) := by
      cases N with
      | zero => simp
      | succ m => simp [Nat.descFactorial_succ, Nat.descFactorial_one, Nat.mul_comm]
    rw [h2, Nat.cast_mul, Nat.cast_sub hN]
    norm_num
  rw [EX2, hcard, div_eq_inv_mul]

theorem integral_Y2 (C : Fin N → ℝ) (f : ℝ → ℝ) :
    ∫ ω : ΩY N 2, f (C (ω 0) + C (ω 1)) ∂(unif (ΩY N 2)) = EY2 C f := by
  rw [integral_unif]
  have hsum : (∑ ω : ΩY N 2, f (C (ω 0) + C (ω 1)))
      = ∑ i, ∑ j, f (C i + C j) :=
    sum_Y_two (N := N) (h := fun i j => f (C i + C j))
  rw [hsum]
  have hcard : (Fintype.card (ΩY N 2) : ℝ) = (N : ℝ) ^ 2 := by
    simp [ΩY]
  rw [EY2, hcard, div_eq_inv_mul]

theorem theorem4_two_integral {C : Fin N → ℝ} {f : ℝ → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hN : 1 < N) :
    ∫ ω : ΩX N 2, f (C (ω 0) + C (ω 1)) ∂(unif (ΩX N 2))
      ≤ ∫ ω : ΩY N 2, f (C (ω 0) + C (ω 1)) ∂(unif (ΩY N 2)) := by
  rw [integral_X2 C f (le_of_lt hN), integral_Y2 C f]
  exact theorem4_two hf hN

end

end Hoeffding

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Hoeffding

noncomputable section

variable {N : ℕ}

def valuePermEquiv (π : Equiv.Perm (Fin N)) {n : ℕ} : ΩX N n ≃ ΩX N n where
  toFun ω := ⟨fun k => π (ω k), π.injective.comp ω.injective⟩
  invFun ω := ⟨fun k => π.symm (ω k), π.symm.injective.comp ω.injective⟩
  left_inv ω := by
    ext k
    simp
  right_inv ω := by
    ext k
    simp

def pairPerm (a b a' b' : Fin N) : Equiv.Perm (Fin N) :=
  (Equiv.swap a a').trans (Equiv.swap ((Equiv.swap a a') b) b')

lemma pairPerm_apply_left {a b a' b' : Fin N} (ha : a ≠ b) (hb : a' ≠ b') :
    pairPerm a b a' b' a = a' := by
  have hc : (Equiv.swap a a') b ≠ a' := by
    intro h
    have h' := (Equiv.swap_apply_eq_iff).mp h
    rw [Equiv.swap_apply_right] at h'
    exact ha h'.symm
  unfold pairPerm
  rw [Equiv.trans_apply, Equiv.swap_apply_left]
  rw [Equiv.swap_apply_of_ne_of_ne hc.symm hb]

lemma pairPerm_apply_right (a b a' b' : Fin N) : pairPerm a b a' b' b = b' := by
  unfold pairPerm
  rw [Equiv.trans_apply, Equiv.swap_apply_left]

lemma fiber_single_card_eq {n : ℕ} (i : Fin n) (a a' : Fin N) :
    Fintype.card {ω : ΩX N n // ω.1 i = a} = Fintype.card {ω : ΩX N n // ω.1 i = a'} := by
  refine Fintype.card_congr ?_
  set π : Equiv.Perm (Fin N) := Equiv.swap a a' with hπ
  have hπa : π a = a' := Equiv.swap_apply_left a a'
  have hπsa : π.symm a' = a := by
    rw [Equiv.symm_apply_eq]
    exact hπa.symm
  refine
    { toFun := fun ω => ⟨valuePermEquiv π ω, ?_⟩
      invFun := fun ω => ⟨valuePermEquiv π.symm ω, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · have h := congrArg π ω.2
    simpa [valuePermEquiv, hπa] using h
  · have h := congrArg π.symm ω.2
    simpa [valuePermEquiv, hπsa] using h
  · intro ω
    ext k
    simp [valuePermEquiv]
  · intro ω
    ext k
    simp [valuePermEquiv]

lemma fiber_pair_card_eq {n : ℕ} {i j : Fin n} (hij : i ≠ j) {a b a' b' : Fin N}
    (ha : a ≠ b) (hb : a' ≠ b') :
    Fintype.card {ω : ΩX N n // (ω.1 i, ω.1 j) = (a, b)}
      = Fintype.card {ω : ΩX N n // (ω.1 i, ω.1 j) = (a', b')} := by
  refine Fintype.card_congr ?_
  set π : Equiv.Perm (Fin N) := pairPerm a b a' b' with hπ
  have hπa : π a = a' := pairPerm_apply_left ha hb
  have hπb : π b = b' := pairPerm_apply_right a b a' b'
  have hπsa : π.symm a' = a := by
    rw [Equiv.symm_apply_eq]
    exact hπa.symm
  have hπsb : π.symm b' = b := by
    rw [Equiv.symm_apply_eq]
    exact hπb.symm
  refine
    { toFun := fun ω => ⟨valuePermEquiv π ω, ?_⟩
      invFun := fun ω => ⟨valuePermEquiv π.symm ω, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · refine Prod.ext ?_ ?_
    · have h : ω.1 i = a := by simpa using congrArg Prod.fst ω.2
      show π (ω.1 i) = a'
      rw [h, hπa]
    · have h : ω.1 j = b := by simpa using congrArg Prod.snd ω.2
      show π (ω.1 j) = b'
      rw [h, hπb]
  · refine Prod.ext ?_ ?_
    · have h : ω.1 i = a' := by simpa using congrArg Prod.fst ω.2
      show π.symm (ω.1 i) = a
      rw [h, hπsa]
    · have h : ω.1 j = b' := by simpa using congrArg Prod.snd ω.2
      show π.symm (ω.1 j) = b
      rw [h, hπsb]
  · intro ω
    ext k
    simp [valuePermEquiv]
  · intro ω
    ext k
    simp [valuePermEquiv]

lemma sum_fiber_single_card {n : ℕ} (i : Fin n) :
    (∑ a : Fin N, (Fintype.card {ω : ΩX N n // ω.1 i = a} : ℝ))
      = (Fintype.card (ΩX N n) : ℝ) := by
  have hc : (Fintype.card (Σ a : Fin N, {ω : ΩX N n // ω.1 i = a}) : ℝ)
      = (Fintype.card (ΩX N n) : ℝ) := by
    exact_mod_cast Fintype.card_congr (Equiv.sigmaFiberEquiv (fun ω : ΩX N n => ω.1 i))
  rw [← hc, Fintype.card_sigma, Nat.cast_sum]

lemma sum_fiber_pair_card {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (∑ p : Fin N × Fin N,
        (Fintype.card {ω : ΩX N n // (ω.1 i, ω.1 j) = p} : ℝ))
      = (Fintype.card (ΩX N n) : ℝ) := by
  have hc : (Fintype.card (Σ p : Fin N × Fin N,
      {ω : ΩX N n // (ω.1 i, ω.1 j) = p}) : ℝ) = (Fintype.card (ΩX N n) : ℝ) := by
    exact_mod_cast Fintype.card_congr
      (Equiv.sigmaFiberEquiv (fun ω : ΩX N n => (ω.1 i, ω.1 j)))
  rw [← hc, Fintype.card_sigma, Nat.cast_sum]

lemma card_filter_ne {N : ℕ} (hN2 : 2 ≤ N) :
    (Finset.univ.filter (fun p : Fin N × Fin N => p.1 ≠ p.2)).card = N * (N - 1) := by
  have h1 : Fintype.card {p : Fin N × Fin N // p.1 ≠ p.2} = N * (N - 1) := by
    have he : {p : Fin N × Fin N // p.1 ≠ p.2} ≃ Σ a : Fin N, {b : Fin N // b ≠ a} :=
      { toFun := fun p => ⟨p.val.1, ⟨p.val.2, p.property.symm⟩⟩
        invFun := fun s => ⟨(s.1, s.2.1), s.2.2.symm⟩
        left_inv := by intro p; rfl
        right_inv := by intro s; rfl }
    calc Fintype.card {p : Fin N × Fin N // p.1 ≠ p.2}
        = Fintype.card (Σ a : Fin N, {b : Fin N // b ≠ a}) := Fintype.card_congr he
      _ = ∑ a : Fin N, Fintype.card {b : Fin N // b ≠ a} := Fintype.card_sigma
      _ = ∑ _a : Fin N, (N - 1) := by
          apply Finset.sum_congr rfl
          intro a _
          have hf : (Finset.univ.filter (fun b : Fin N => b ≠ a)).card = N - 1 := by
            have hset : (Finset.univ.filter (fun b : Fin N => b ≠ a)) = Finset.univ.erase a := by
              ext b; simp [Finset.mem_erase]
            rw [hset, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
          rw [← hf, Fintype.card_subtype]
      _ = N * (N - 1) := by simp [Finset.sum_const]
  exact (Fintype.card_subtype (fun p : Fin N × Fin N => p.1 ≠ p.2)).symm.trans h1

lemma card_fiber_single {n : ℕ} (hN : 0 < N) (i : Fin n) (a : Fin N) :
    (Fintype.card {ω : ΩX N n // ω.1 i = a} : ℝ)
      = (Fintype.card (ΩX N n) : ℝ) / (N : ℝ) := by
  have heq : ∀ a' : Fin N, (Fintype.card {ω : ΩX N n // ω.1 i = a'} : ℝ)
      = (Fintype.card {ω : ΩX N n // ω.1 i = a} : ℝ) := by
    intro a'
    exact_mod_cast (fiber_single_card_eq i a' a)
  have hsum : (∑ a' : Fin N, (Fintype.card {ω : ΩX N n // ω.1 i = a'} : ℝ))
      = (N : ℝ) * (Fintype.card {ω : ΩX N n // ω.1 i = a} : ℝ) := by
    rw [Finset.sum_congr rfl (fun a' _ => heq a'), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have htot := sum_fiber_single_card (N := N) (n := n) i
  rw [hsum] at htot
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
  rw [eq_div_iff hN0]
  linarith

lemma card_fiber_pair {n : ℕ} (hN : 0 < N) (hNn : n ≤ N) {i j : Fin n} (hij : i ≠ j)
    {a b : Fin N} (hab : a ≠ b) :
    (Fintype.card {ω : ΩX N n // (ω.1 i, ω.1 j) = (a, b)} : ℝ)
      = (Fintype.card (ΩX N n) : ℝ) / ((N : ℝ) * ((N : ℝ) - 1)) := by
  have hN2 : 2 ≤ N := le_trans (by omega : 2 ≤ n) hNn
  set a0 : Fin N := ⟨0, by omega⟩ with ha0
  set b0 : Fin N := ⟨1, by omega⟩ with hb0
  have ha0b0 : a0 ≠ b0 := by
    intro h
    have := congrArg Fin.val h
    simp [ha0, hb0] at this
  have heq : ∀ p : Fin N × Fin N, p.1 ≠ p.2 →
      (Fintype.card {ω : ΩX N n // (ω.1 i, ω.1 j) = p} : ℝ)
        = (Fintype.card {ω : ΩX N n // (ω.1 i, ω.1 j) = (a0, b0)} : ℝ) := by
    intro p hp
    exact_mod_cast (fiber_pair_card_eq hij hp ha0b0)
  have hdiag : ∀ c : Fin N,
      (Fintype.card {ω : ΩX N n // (ω.1 i, ω.1 j) = (c, c)} : ℝ) = 0 := by
    intro c
    haveI : IsEmpty {ω : ΩX N n // (ω.1 i, ω.1 j) = (c, c)} :=
      ⟨fun ω => by
        have h1 : ω.1 i = c := by simpa using congrArg Prod.fst ω.2
        have h2 : ω.1 j = c := by simpa using congrArg Prod.snd ω.2
        have h1' : ω.1 i = ω.1 j := by rw [h1, h2]
        exact hij (ω.1.injective h1')⟩
    exact_mod_cast Fintype.card_eq_zero
  have hfilter : (∑ p ∈ (Finset.univ.filter (fun p : Fin N × Fin N => p.1 ≠ p.2)),
      (Fintype.card {ω : ΩX N n // (ω.1 i, ω.1 j) = p} : ℝ))
      = (Fintype.card (ΩX N n) : ℝ) := by
    rw [Finset.sum_filter]
    calc (∑ p : Fin N × Fin N, if p.1 ≠ p.2 then
            (Fintype.card {ω : ΩX N n // (ω.1 i, ω.1 j) = p} : ℝ) else 0)
        = ∑ p : Fin N × Fin N, (Fintype.card {ω : ΩX N n // (ω.1 i, ω.1 j) = p} : ℝ) := by
          apply Finset.sum_congr rfl
          intro p _
          rcases p with ⟨x, y⟩
          by_cases hxy : x = y
          · have hpp : ¬ x ≠ y := not_ne_iff.mpr hxy
            rw [if_neg hpp, hxy]
            exact (hdiag y).symm
          · exact if_pos hxy
      _ = _ := sum_fiber_pair_card (N := N) (n := n) hij
  have hN1' : 1 ≤ N := le_trans (by norm_num) hN2
  have hcountR : ((Finset.univ.filter (fun p : Fin N × Fin N => p.1 ≠ p.2)).card : ℝ)
      = (N : ℝ) * ((N : ℝ) - 1) := by
    rw [card_filter_ne hN2, Nat.cast_mul, Nat.cast_sub hN1']
    push_cast
    ring
  rw [Finset.sum_congr rfl (fun p hp => heq p (Finset.mem_filter.mp hp).2)] at hfilter
  rw [Finset.sum_const, nsmul_eq_mul, hcountR] at hfilter
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
  have hN1 : ((N : ℝ) - 1) ≠ 0 := by
    have : (1:ℝ) < N := by exact_mod_cast hN2
    linarith
  have hFab : (Fintype.card {ω : ΩX N n // (ω.1 i, ω.1 j) = (a, b)} : ℝ)
      = (Fintype.card {ω : ΩX N n // (ω.1 i, ω.1 j) = (a0, b0)} : ℝ) := by
    exact_mod_cast (fiber_pair_card_eq hij hab ha0b0)
  rw [hFab, eq_div_iff (mul_ne_zero hN0 hN1)]
  calc (Fintype.card {ω : ΩX N n // (ω.1 i, ω.1 j) = (a0, b0)} : ℝ) * ((N : ℝ) * ((N : ℝ) - 1))
      = (N : ℝ) * ((N : ℝ) - 1) * (Fintype.card {ω : ΩX N n // (ω.1 i, ω.1 j) = (a0, b0)} : ℝ) := by ring
    _ = (Fintype.card (ΩX N n) : ℝ) := hfilter

lemma card_fiber_single' {n : ℕ} (hN : 0 < N) (i : Fin n) (a : Fin N) :
    (Fintype.card {ω : ΩX N n // ω i = a} : ℝ)
      = (Fintype.card (ΩX N n) : ℝ) / (N : ℝ) := by
  convert card_fiber_single (N := N) (n := n) hN i a using 2

theorem sum_apply_X {n : ℕ} (hN : 0 < N) (i : Fin n) (f : Fin N → ℝ) :
    ∑ ω : ΩX N n, f (ω i) = ((Fintype.card (ΩX N n) : ℝ) / (N : ℝ)) * ∑ a, f a := by
  classical
  have hsum := Finset.sum_fiberwise (s := (Finset.univ : Finset (ΩX N n)))
    (g := fun ω : ΩX N n => ω i) (f := fun ω => f (ω i))
  rw [← hsum]
  have hinner : ∀ a : Fin N,
      ∑ ω ∈ (Finset.univ.filter (fun ω : ΩX N n => ω i = a)), f (ω i)
        = (Fintype.card {ω : ΩX N n // ω i = a} : ℝ) * f a := by
    intro a
    have h1 : ∀ ω ∈ (Finset.univ.filter (fun ω : ΩX N n => ω i = a)), f (ω i) = f a := by
      intro ω hω
      rw [(Finset.mem_filter.mp hω).2]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
    congr 1
    exact_mod_cast (Fintype.card_subtype (fun ω : ΩX N n => ω i = a)).symm
  rw [Finset.sum_congr rfl (fun a _ => hinner a)]
  rw [Finset.sum_congr rfl (fun a _ => by
        rw [card_fiber_single' (N := N) (n := n) hN i a])]
  rw [← Finset.mul_sum]

lemma card_fiber_pair_p {n : ℕ} (hN : 0 < N) (hNn : n ≤ N) {i j : Fin n} (hij : i ≠ j)
    {p : Fin N × Fin N} (hp : p.1 ≠ p.2) :
    (Fintype.card {ω : ΩX N n // (ω i, ω j) = p} : ℝ)
      = (Fintype.card (ΩX N n) : ℝ) / ((N : ℝ) * ((N : ℝ) - 1)) := by
  rcases p with ⟨a, b⟩
  exact card_fiber_pair (N := N) (n := n) hN hNn hij hp

theorem sum_pair_X {n : ℕ} (hN : 0 < N) (hNn : n ≤ N) (hn : 2 ≤ n) {i j : Fin n}
    (hij : i ≠ j) (f g : Fin N → ℝ) :
    ∑ ω : ΩX N n, f (ω i) * g (ω j)
      = ((Fintype.card (ΩX N n) : ℝ) / ((N : ℝ) * ((N : ℝ) - 1))) *
          ((∑ a, f a) * (∑ b, g b) - ∑ a, f a * g a) := by
  classical
  have hmaps : ∀ ω ∈ (Finset.univ : Finset (ΩX N n)),
      (ω i, ω j) ∈ (Finset.univ.filter (fun p : Fin N × Fin N => p.1 ≠ p.2)) := by
    intro ω _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    intro h
    exact hij (ω.injective h)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (f := fun ω => f (ω i) * g (ω j))]
  have hinner : ∀ p ∈ (Finset.univ.filter (fun p : Fin N × Fin N => p.1 ≠ p.2)),
      ∑ ω ∈ (Finset.univ.filter (fun ω : ΩX N n => (ω i, ω j) = p)), f (ω i) * g (ω j)
        = (Fintype.card {ω : ΩX N n // (ω i, ω j) = p} : ℝ) * (f p.1 * g p.2) := by
    intro p _
    have h1 : ∀ ω ∈ (Finset.univ.filter (fun ω : ΩX N n => (ω i, ω j) = p)),
        f (ω i) * g (ω j) = f p.1 * g p.2 := by
      intro ω hω
      have hp := (Finset.mem_filter.mp hω).2
      have hf : ω i = p.1 := by simpa using congrArg Prod.fst hp
      have hg : ω j = p.2 := by simpa using congrArg Prod.snd hp
      rw [hf, hg]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
    congr 1
    exact_mod_cast (Fintype.card_subtype (fun ω : ΩX N n => (ω i, ω j) = p)).symm
  rw [Finset.sum_congr rfl (fun p hp => hinner p hp)]
  rw [Finset.sum_congr rfl (fun p hp => by
        rw [card_fiber_pair_p (N := N) (n := n) hN hNn hij (Finset.mem_filter.mp hp).2])]
  rw [← Finset.mul_sum]
  congr 1
  have hprod : (∑ a, f a) * (∑ b, g b) = ∑ p : Fin N × Fin N, f p.1 * g p.2 := by
    rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
  have hdiag : (∑ p ∈ (Finset.univ.filter (fun p : Fin N × Fin N => ¬ p.1 ≠ p.2)),
      f p.1 * g p.2) = ∑ a, f a * g a := by
    refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
    · intro p _; exact Finset.mem_univ _
    · intro p hp q hq hpq
      have hp' : p.1 = p.2 := not_ne_iff.mp (Finset.mem_filter.mp hp).2
      have hq' : q.1 = q.2 := not_ne_iff.mp (Finset.mem_filter.mp hq).2
      exact Prod.ext hpq (by rw [← hp', ← hq', hpq])
    · intro b _
      exact ⟨(b, b), by simp, rfl⟩
    · intro p hp
      have hp' : p.1 = p.2 := not_ne_iff.mp (Finset.mem_filter.mp hp).2
      rw [hp']
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (s := (Finset.univ : Finset (Fin N × Fin N)))
    (p := fun p : Fin N × Fin N => p.1 ≠ p.2) (f := fun p => f p.1 * g p.2)
  rw [hprod]
  have hA : (∑ p ∈ (Finset.univ.filter (fun p : Fin N × Fin N => p.1 ≠ p.2)), f p.1 * g p.2)
      = (∑ p : Fin N × Fin N, f p.1 * g p.2) - ∑ a, f a * g a := by
    rw [hdiag] at hsplit
    linarith
  exact hA

end

end Hoeffding

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Hoeffding

noncomputable section

variable {N : ℕ}

theorem sum_comp_apply_pair (f g : Fin N → ℝ) {n : ℕ} (hn : 2 ≤ n) {i j : Fin n}
    (hij : i ≠ j) :
    ∑ ω : ΩY N n, f (ω i) * g (ω j)
      = (N : ℝ) ^ (n - 2) * (∑ a, f a) * (∑ b, g b) := by
  classical
  have h := Finset.sum_prod_piFinset (ι := Fin n) (κ := Fin N)
    (s := (Finset.univ : Finset (Fin N)))
    (g := fun m (a : Fin N) => if m = i then f a else if m = j then g a else (1 : ℝ))
  rw [Fintype.piFinset_univ] at h
  have hji : j ≠ i := hij.symm
  have hjmem : j ∈ (Finset.univ : Finset (Fin n)) \ {i} := by simp [hji]
  have hleft : ∀ ω : ΩY N n,
      (∏ m, (if m = i then f (ω m) else if m = j then g (ω m) else (1 : ℝ)))
        = f (ω i) * g (ω j) := by
    intro ω
    set H : Fin n → ℝ := fun m => if m = i then f (ω m) else if m = j then g (ω m) else (1 : ℝ)
      with hH
    have hHij : H i = f (ω i) := by simp [hH]
    have hHjj : H j = g (ω j) := by simp [hH, hji]
    have hH1 : ∀ m : Fin n, m ≠ i → m ≠ j → H m = 1 := by
      intro m hmi hmj
      simp [hH, hmi, hmj]
    rw [Finset.prod_eq_mul_prod_sdiff_singleton (s := (Finset.univ : Finset (Fin n))) i H]
    · rw [Finset.prod_eq_mul_prod_sdiff_singleton (s := (Finset.univ : Finset (Fin n)) \ {i}) j H]
      · rw [hHij, hHjj]
        have hrest : ∏ m ∈ ((Finset.univ : Finset (Fin n)) \ {i}) \ {j}, H m = 1 := by
          apply Finset.prod_eq_one
          intro m hm
          simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_univ, true_and] at hm
          exact hH1 m hm.1 hm.2
        rw [hrest, mul_one]
      · exact fun h => absurd hjmem h
    · exact fun h => absurd (Finset.mem_univ i) h
  have hright : (∏ m : Fin n, (∑ a : Fin N,
      (if m = i then f a else if m = j then g a else (1 : ℝ))))
      = (N : ℝ) ^ (n - 2) * (∑ a, f a) * (∑ b, g b) := by
    set K : Fin n → ℝ := fun m => ∑ a : Fin N,
      (if m = i then f a else if m = j then g a else (1 : ℝ)) with hK
    have hKi : K i = ∑ a, f a := by simp [hK]
    have hKj : K j = ∑ b, g b := by simp [hK, hji]
    have hK1 : ∀ m : Fin n, m ≠ i → m ≠ j → K m = (N : ℝ) := by
      intro m hmi hmj
      simp only [hK]
      have h1 : ∀ a : Fin N, (if m = i then f a else if m = j then g a else (1 : ℝ)) = 1 := by
        intro a; simp [hmi, hmj]
      rw [Finset.sum_congr rfl (fun a _ => h1 a)]
      simp
    rw [Finset.prod_eq_mul_prod_sdiff_singleton (s := (Finset.univ : Finset (Fin n))) i K]
    · rw [Finset.prod_eq_mul_prod_sdiff_singleton (s := (Finset.univ : Finset (Fin n)) \ {i}) j K]
      · rw [hKi, hKj]
        have hrest : ∏ m ∈ ((Finset.univ : Finset (Fin n)) \ {i}) \ {j}, K m
            = (N : ℝ) ^ (n - 2) := by
          have h1 : ∀ m ∈ ((Finset.univ : Finset (Fin n)) \ {i}) \ {j}, K m = (N : ℝ) := by
            intro m hm
            simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_univ, true_and] at hm
            exact hK1 m hm.1 hm.2
          rw [Finset.prod_congr rfl h1, Finset.prod_const]
          congr 1
          have h1c : ((Finset.univ : Finset (Fin n)) \ {i}).card = n - 1 := by
            rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem (Finset.mem_univ i),
              Finset.card_univ, Fintype.card_fin]
          have hj' : j ∈ (Finset.univ : Finset (Fin n)).erase i :=
            Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
          have h2c : (({j} : Finset (Fin n)) ∩ ((Finset.univ : Finset (Fin n)) \ {i})).card = 1 := by
            rw [Finset.inter_comm, Finset.sdiff_singleton_eq_erase,
              Finset.inter_singleton_of_mem hj', Finset.card_singleton]
          rw [Finset.card_sdiff, h1c, h2c]
          omega
        rw [hrest]
        ring
      · exact fun h => absurd hjmem h
    · exact fun h => absurd (Finset.mem_univ i) h
  calc ∑ ω : ΩY N n, f (ω i) * g (ω j)
      = ∑ ω : ΩY N n, ∏ m, (if m = i then f (ω m) else if m = j then g (ω m) else (1 : ℝ)) :=
        Finset.sum_congr rfl (fun ω _ => (hleft ω).symm)
    _ = (N : ℝ) ^ (n - 2) * (∑ a, f a) * (∑ b, g b) := by rw [h, hright]

variable (C : Fin N → ℝ) {n : ℕ}

lemma measurable_comp (i : Fin n) : Measurable (fun ω : ΩY N n => C (ω i)) :=
  measurable_of_finite _

theorem integral_comp (hN : 0 < N) {i : Fin n} :
    ∫ ω : ΩY N n, C (ω i) ∂(unif (ΩY N n)) = popMean C := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
  have hn1 : 1 ≤ n := hn
  rw [integral_unif, sum_comp_apply C i, card_ΩY, Nat.cast_pow]
  have hpow : (N : ℝ) ^ n = (N : ℝ) ^ (n - 1) * (N : ℝ) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega]
    rw [pow_succ]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
  have hpN : (N : ℝ) ^ (n - 1) ≠ 0 := pow_ne_zero _ hN0
  rw [hpow, popMean_apply]
  field_simp

theorem integral_comp_sq (hN : 0 < N) {i : Fin n} :
    ∫ ω : ΩY N n, (C (ω i)) ^ 2 ∂(unif (ΩY N n)) = (∑ j, (C j) ^ 2) / (N : ℝ) := by
  rw [integral_unif, sum_comp_apply (fun j => (C j) ^ 2) i, card_ΩY, Nat.cast_pow]
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
  have hn1 : 1 ≤ n := hn
  have hpow : (N : ℝ) ^ n = (N : ℝ) ^ (n - 1) * (N : ℝ) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega]
    rw [pow_succ]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
  have hpN : (N : ℝ) ^ (n - 1) ≠ 0 := pow_ne_zero _ hN0
  rw [hpow]
  field_simp

theorem integral_comp_pair (hN : 0 < N) (hn : 2 ≤ n) {i j : Fin n} (hij : i ≠ j) :
    ∫ ω : ΩY N n, C (ω i) * C (ω j) ∂(unif (ΩY N n))
      = popMean C * popMean C := by
  rw [integral_unif, sum_comp_apply_pair C C hn hij, card_ΩY, Nat.cast_pow]
  have hpow : (N : ℝ) ^ n = (N : ℝ) ^ (n - 2) * (N : ℝ) ^ 2 := by
    conv_lhs => rw [show n = (n - 2) + 2 by omega]
    rw [pow_add]
  rw [hpow, popMean_apply]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
  field_simp

lemma memLp_comp (hN : 0 < N) (i : Fin n) :
    MemLp (fun ω : ΩY N n => C (ω i)) 2 (unif (ΩY N n)) := by
  haveI : Nonempty (ΩY N n) := ⟨fun _ => ⟨0, hN⟩⟩
  haveI : IsProbabilityMeasure (unif (ΩY N n)) := instIsProbabilityMeasureUnif _
  refine MemLp.of_bound (measurable_comp C i).aestronglyMeasurable (∑ j, |C j|) ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun j => |C j|) (fun j _ => abs_nonneg _) (Finset.mem_univ (ω i))

theorem variance_comp (hN : 0 < N) (i : Fin n) :
    variance (fun ω : ΩY N n => C (ω i)) (unif (ΩY N n)) = popVar C := by
  haveI : Nonempty (ΩY N n) := ⟨fun _ => ⟨0, hN⟩⟩
  haveI : IsProbabilityMeasure (unif (ΩY N n)) := instIsProbabilityMeasureUnif _
  rw [variance_eq_sub (memLp_comp C hN i), popVar_eq (N := N) hN]
  simp only [Pi.pow_apply]
  rw [integral_comp_sq C hN, integral_comp C hN]

theorem covariance_comp_pair (hN : 0 < N) {i j : Fin n} (hij : i ≠ j) :
    cov[fun ω : ΩY N n => C (ω i), fun ω => C (ω j); unif (ΩY N n)] = 0 := by
  haveI : Nonempty (ΩY N n) := ⟨fun _ => ⟨0, hN⟩⟩
  haveI : IsProbabilityMeasure (unif (ΩY N n)) := instIsProbabilityMeasureUnif _
  have hn : 2 ≤ n := by
    have h2 : ({i, j} : Finset (Fin n)).card = 2 := by simp [hij]
    have hle : ({i, j} : Finset (Fin n)).card ≤ n := by
      have h := Finset.card_le_card (Finset.subset_univ ({i, j} : Finset (Fin n)))
      simpa [Finset.card_univ, Fintype.card_fin] using h
    omega
  rw [covariance_eq_sub (memLp_comp C hN i) (memLp_comp C hN j)]
  simp only [Pi.mul_apply]
  rw [integral_comp_pair C hN hn hij, integral_comp C hN, integral_comp C hN]
  ring

theorem variance_sumY (hN : 0 < N) :
    variance (fun ω : ΩY N n => ∑ i, C (ω i)) (unif (ΩY N n)) = (n : ℝ) * popVar C := by
  haveI : Nonempty (ΩY N n) := ⟨fun _ => ⟨0, hN⟩⟩
  haveI : IsProbabilityMeasure (unif (ΩY N n)) := instIsProbabilityMeasureUnif _
  have hfun : (fun ω : ΩY N n => ∑ i, C (ω i)) = ∑ i, (fun ω => C (ω i)) := by
    funext ω
    simp
  rw [hfun, variance_sum (fun i => memLp_comp C hN i)]
  have hinner : ∀ i : Fin n,
      (∑ j, cov[fun ω : ΩY N n => C (ω i), fun ω => C (ω j); unif (ΩY N n)]) = popVar C := by
    intro i
    rw [Finset.sum_eq_single i]
    · rw [covariance_self (measurable_comp C i).aemeasurable, variance_comp C hN i]
    · intro j _ hj
      exact covariance_comp_pair C hN (Ne.symm hj)
    · intro h; exact absurd (Finset.mem_univ i) h
  calc (∑ i, ∑ j, cov[fun ω : ΩY N n => C (ω i), fun ω => C (ω j); unif (ΩY N n)])
      = ∑ i, popVar C := Finset.sum_congr rfl (fun i _ => hinner i)
    _ = (n : ℝ) * popVar C := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem variance_sampleMean_Y (hN : 0 < N) (hn : 0 < n) :
    variance (fun ω : ΩY N n => (n : ℝ)⁻¹ * ∑ i, C (ω i)) (unif (ΩY N n))
      = popVar C / (n : ℝ) := by
  haveI : Nonempty (ΩY N n) := ⟨fun _ => ⟨0, hN⟩⟩
  haveI : IsProbabilityMeasure (unif (ΩY N n)) := instIsProbabilityMeasureUnif _
  rw [variance_const_mul, variance_sumY C hN]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
  field_simp

end

end Hoeffding

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Hoeffding

noncomputable section

variable {N : ℕ}
variable (C : Fin N → ℝ) {n : ℕ}

lemma nonempty_ΩX (hNn : n ≤ N) : Nonempty (ΩX N n) :=
  ⟨⟨fun k => ⟨k.1, lt_of_lt_of_le k.2 hNn⟩,
      fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩⟩

theorem integral_comp_X (hN : 0 < N) (hNn : n ≤ N) {i : Fin n} :
    ∫ ω : ΩX N n, C (ω i) ∂(unif (ΩX N n)) = popMean C := by
  rw [integral_unif', sum_apply_X hN i C, popMean_apply]
  have hcard : (Fintype.card (ΩX N n) : ℝ) ≠ 0 := by
    rw [card_ΩX]
    exact_mod_cast (Nat.descFactorial_pos.mpr hNn).ne'
  field_simp

theorem integral_comp_sq_X (hN : 0 < N) (hNn : n ≤ N) {i : Fin n} :
    ∫ ω : ΩX N n, (C (ω i)) ^ 2 ∂(unif (ΩX N n)) = (∑ j, (C j) ^ 2) / (N : ℝ) := by
  rw [integral_unif', sum_apply_X hN i (fun a => (C a) ^ 2)]
  have hcard : (Fintype.card (ΩX N n) : ℝ) ≠ 0 := by
    rw [card_ΩX]
    exact_mod_cast (Nat.descFactorial_pos.mpr hNn).ne'
  field_simp

theorem integral_comp_pair_X (hN : 0 < N) (hNn : n ≤ N) (hn : 2 ≤ n) {i j : Fin n}
    (hij : i ≠ j) :
    ∫ ω : ΩX N n, C (ω i) * C (ω j) ∂(unif (ΩX N n))
      = ((∑ a, C a) * (∑ a, C a) - ∑ a, C a * C a)
          / ((N : ℝ) * ((N : ℝ) - 1)) := by
  rw [integral_unif', sum_pair_X hN hNn hn hij C C]
  have hcard : (Fintype.card (ΩX N n) : ℝ) ≠ 0 := by
    rw [card_ΩX]
    exact_mod_cast (Nat.descFactorial_pos.mpr hNn).ne'
  have hN2 : 2 ≤ N := le_trans hn hNn
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
  have hN1 : ((N : ℝ) - 1) ≠ 0 := by
    have : (1:ℝ) < N := by exact_mod_cast hN2
    linarith
  field_simp

lemma memLp_comp_X (hN : 0 < N) (hNn : n ≤ N) (i : Fin n) :
    MemLp (fun ω : ΩX N n => C (ω i)) 2 (unif (ΩX N n)) := by
  haveI : Nonempty (ΩX N n) := nonempty_ΩX hNn
  haveI : IsProbabilityMeasure (unif (ΩX N n)) := instIsProbabilityMeasureUnif _
  refine MemLp.of_bound (measurable_of_finite _).aestronglyMeasurable (∑ j, |C j|) ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun j => |C j|) (fun j _ => abs_nonneg _) (Finset.mem_univ (ω i))

theorem variance_comp_X (hN : 0 < N) (hNn : n ≤ N) (i : Fin n) :
    variance (fun ω : ΩX N n => C (ω i)) (unif (ΩX N n)) = popVar C := by
  haveI : Nonempty (ΩX N n) := nonempty_ΩX hNn
  haveI : IsProbabilityMeasure (unif (ΩX N n)) := instIsProbabilityMeasureUnif _
  rw [variance_eq_sub (memLp_comp_X C hN hNn i), popVar_eq (N := N) hN]
  simp only [Pi.pow_apply]
  rw [integral_comp_sq_X C hN hNn, integral_comp_X C hN hNn]

theorem covariance_comp_pair_X (hN : 0 < N) (hNn : n ≤ N) (hn : 2 ≤ n) {i j : Fin n}
    (hij : i ≠ j) :
    cov[fun ω : ΩX N n => C (ω i), fun ω => C (ω j); unif (ΩX N n)]
      = -(popVar C) / ((N : ℝ) - 1) := by
  have hN2 : 2 ≤ N := le_trans hn hNn
  haveI : Nonempty (ΩX N n) := nonempty_ΩX hNn
  haveI : IsProbabilityMeasure (unif (ΩX N n)) := instIsProbabilityMeasureUnif _
  rw [covariance_eq_sub (memLp_comp_X C hN hNn i) (memLp_comp_X C hN hNn j)]
  simp only [Pi.mul_apply]
  rw [integral_comp_pair_X C hN hNn hn hij, integral_comp_X C hN hNn, integral_comp_X C hN hNn]
  rw [popVar_eq (N := N) hN, popMean_apply]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
  have hN1 : ((N : ℝ) - 1) ≠ 0 := by
    have : (1:ℝ) < N := by exact_mod_cast hN2
    linarith
  field_simp
  ring

theorem variance_sumX (hN : 0 < N) (hNn : n ≤ N) (hn : 2 ≤ n) :
    variance (fun ω : ΩX N n => ∑ i, C (ω i)) (unif (ΩX N n))
      = (n : ℝ) * popVar C * ((N : ℝ) - (n : ℝ)) / ((N : ℝ) - 1) := by
  have hN2 : 2 ≤ N := le_trans hn hNn
  have hn1 : 1 ≤ n := le_trans (by norm_num) hn
  haveI : Nonempty (ΩX N n) := nonempty_ΩX hNn
  haveI : IsProbabilityMeasure (unif (ΩX N n)) := instIsProbabilityMeasureUnif _
  have hfun : (fun ω : ΩX N n => ∑ i, C (ω i)) = ∑ i, (fun ω => C (ω i)) := by
    funext ω
    simp
  rw [hfun, variance_sum (fun i => memLp_comp_X C hN hNn i)]
  have hinner : ∀ i : Fin n,
      (∑ j, cov[fun ω : ΩX N n => C (ω i), fun ω => C (ω j); unif (ΩX N n)])
        = popVar C * ((N : ℝ) - (n : ℝ)) / ((N : ℝ) - 1) := by
    intro i
    have hoff : (∑ j ∈ (Finset.univ.erase i),
        cov[fun ω : ΩX N n => C (ω i), fun ω => C (ω j); unif (ΩX N n)])
        = ((n - 1 : ℕ) : ℝ) * (-(popVar C) / ((N : ℝ) - 1)) := by
      rw [Finset.sum_congr rfl (fun j hj => covariance_comp_pair_X C hN hNn hn
        (by simpa using ((Finset.mem_erase.mp hj).1).symm)), Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hoff,
      covariance_self (measurable_of_finite _).aemeasurable, variance_comp_X C hN hNn i]
    rw [show (((n - 1 : ℕ) : ℝ)) = (n : ℝ) - 1 by
      rw [Nat.cast_sub hn1]; norm_num]
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
    have hN1 : ((N : ℝ) - 1) ≠ 0 := by
      have : (1:ℝ) < N := by exact_mod_cast hN2
      linarith
    field_simp
    ring
  calc (∑ i, ∑ j, cov[fun ω : ΩX N n => C (ω i), fun ω => C (ω j); unif (ΩX N n)])
      = ∑ i, (popVar C * ((N : ℝ) - (n : ℝ)) / ((N : ℝ) - 1)) :=
        Finset.sum_congr rfl (fun i _ => hinner i)
    _ = (n : ℝ) * popVar C * ((N : ℝ) - (n : ℝ)) / ((N : ℝ) - 1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

theorem variance_sampleMean_X (hN : 0 < N) (hNn : n ≤ N) (hn : 2 ≤ n) :
    variance (fun ω : ΩX N n => (n : ℝ)⁻¹ * ∑ i, C (ω i)) (unif (ΩX N n))
      = popVar C / (n : ℝ) * ((N : ℝ) - (n : ℝ)) / ((N : ℝ) - 1) := by
  have hN2 : 2 ≤ N := le_trans hn hNn
  have hn0 : (n : ℝ) ≠ 0 := by
    have : 0 < n := lt_of_lt_of_le (by norm_num) hn
    exact Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp this)
  haveI : Nonempty (ΩX N n) := nonempty_ΩX hNn
  haveI : IsProbabilityMeasure (unif (ΩX N n)) := instIsProbabilityMeasureUnif _
  rw [variance_const_mul, variance_sumX C hN hNn hn]
  have hN1 : ((N : ℝ) - 1) ≠ 0 := by
    have : (1:ℝ) < N := by exact_mod_cast hN2
    linarith
  field_simp

end

end Hoeffding

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Hoeffding

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]
variable {μ : Measure Ω}
variable {m t : ℝ}

def A1 (m t : ℝ) (n : ℕ) : ℝ := Real.exp (-(n : ℝ) * klDiv m t)

def A2 (m t : ℝ) (n : ℕ) : ℝ := Real.exp (-(n : ℝ) * t ^ 2 * gfun m)

def A3 (t : ℝ) (n : ℕ) : ℝ := Real.exp (-2 * (n : ℝ) * t ^ 2)

theorem A1_eq_klBound_pow {m t : ℝ} {n : ℕ} (hm0 : 0 < m) (hm1 : m < 1) (ht0 : 0 < t)
    (ht1 : t < 1 - m) :
    A1 m t n = (klBound m t) ^ n := by
  rw [A1, klBound_eq_exp_neg_klDiv hm0 hm1 ht0 ht1, ← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem A1_le_A2 {m t : ℝ} {n : ℕ} (hm0 : 0 < m) (hm1 : m < 1) (ht0 : 0 < t)
    (ht1 : t < 1 - m) :
    A1 m t n ≤ A2 m t n := by
  unfold A1 A2
  apply Real.exp_le_exp.mpr
  have hg := Gfun_ge_gfun hm0 hm1 ht0 ht1
  have h1 : klDiv m t = t ^ 2 * Gfun m t := by
    unfold Gfun
    field_simp
  have hn : 0 ≤ (n : ℝ) := by positivity
  have h2 : t ^ 2 * gfun m ≤ klDiv m t := by
    rw [h1]
    exact mul_le_mul_of_nonneg_left hg (sq_nonneg t)
  nlinarith [mul_le_mul_of_nonneg_left h2 hn]

theorem A2_le_A3 {m t : ℝ} {n : ℕ} (hm0 : 0 < m) (hm1 : m < 1) :
    A2 m t n ≤ A3 t n := by
  unfold A2 A3
  apply Real.exp_le_exp.mpr
  have hg := gfun_ge_two hm0 hm1
  have hn : 0 ≤ (n : ℝ) := by positivity
  have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
  have h2 : 2 * ((n : ℝ) * t ^ 2) ≤ (n : ℝ) * t ^ 2 * gfun m := by
    calc 2 * ((n : ℝ) * t ^ 2) = (n : ℝ) * t ^ 2 * 2 := by ring
      _ ≤ (n : ℝ) * t ^ 2 * gfun m := by
          exact mul_le_mul_of_nonneg_left hg (mul_nonneg hn ht2)
  nlinarith [h2]

theorem comparison_chain [IsProbabilityMeasure μ] {ι : Type*} [Fintype ι] [Nonempty ι]
    {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ) (hXm : ∀ i, Measurable (X i))
    (hb : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc 0 1)
    (hm0 : 0 < meanX X μ) (hm1 : meanX X μ < 1) (ht0 : 0 < t) (ht1 : t < 1 - meanX X μ) :
    μ.real (tailEvent X μ t) ≤ A1 (meanX X μ) t (Fintype.card ι) ∧
    A1 (meanX X μ) t (Fintype.card ι) ≤ A2 (meanX X μ) t (Fintype.card ι) ∧
    A2 (meanX X μ) t (Fintype.card ι) ≤ A3 t (Fintype.card ι) := by
  have hpr : μ.real (tailEvent X μ t) ≤ A1 (meanX X μ) t (Fintype.card ι) := by
    have hsharp := theorem1_sharp (μ := μ) h_indep hXm hb hm0 hm1 ht0 ht1
    rwa [A1_eq_klBound_pow hm0 hm1 ht0 ht1]
  exact ⟨hpr,
    A1_le_A2 hm0 hm1 ht0 ht1,
    A2_le_A3 hm0 hm1⟩

theorem gfun_eq_two_iff {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) :
    gfun m = 2 ↔ m = 1 / 2 := by
  constructor
  · intro hg
    rcases lt_or_ge m (1 / 2) with hm | hm
    · 
      exfalso
      have hgd : gfun m = Real.log ((1 - m) / m) / (1 - 2 * m) := by
        rw [gfun, if_pos hm]
      rw [hgd] at hg
      have hpos : 0 < 1 - 2 * m := by linarith
      have hlog : Real.log ((1 - m) / m) = 2 * (1 - 2 * m) := by
        rw [div_eq_iff (ne_of_gt hpos)] at hg
        linarith
      set s : ℝ := 1 - 2 * m with hs
      have hs0 : 0 < s := hpos
      have hs1 : s < 1 := by rw [hs]; linarith
      have h1s : 0 < 1 - s := by linarith
      have hratio : (1 - m) / m = (1 + s) / (1 - s) := by
        rw [hs]; field_simp; ring
      rw [hratio] at hlog
      
      have hstrict : 2 * s < Real.log ((1 + s) / (1 - s)) := by
        rw [show (1 + s) / (1 - s) = 1 + 2 * s / (1 - s) by field_simp; ring]
        have hx : 0 < 2 * s / (1 - s) := by positivity
        have h := Real.lt_log_one_add_of_pos hx
        have hval : 2 * (2 * s / (1 - s)) / (2 * s / (1 - s) + 2) = 2 * s := by
          field_simp
          ring
        rwa [hval] at h
      linarith
    · 
      have hgd : gfun m = 1 / (2 * m * (1 - m)) := by
        rw [gfun, if_neg (not_lt.mpr hm)]
      rw [hgd] at hg
      have h1m : 0 < 1 - m := by linarith
      have hprod : 2 * m * (1 - m) = 1 / 2 := by
        rw [div_eq_iff (by positivity : 2 * m * (1 - m) ≠ 0)] at hg
        linarith
      nlinarith [sq_nonneg (m - 1 / 2)]
  · intro hm
    rw [hm]
    rw [gfun, if_neg (by norm_num : ¬(1 / 2 : ℝ) < 1 / 2)]
    norm_num

theorem Gfun_symmetry {m t : ℝ} (hm0 : 0 < m) (hm : m < 1 / 2) (ht0 : 0 < t)
    (ht1 : t < 1 - m) :
    t ^ 2 * (Gfun m t - gfun m)
      = (1 - 2 * m - t) ^ 2 * (Gfun m (1 - 2 * m - t) - gfun m) := by
  have hm1 : m < 1 := by linarith
  have hg : gfun m = Real.log ((1 - m) / m) / (1 - 2 * m) := by
    rw [gfun, if_pos hm]
  have h1m : (0:ℝ) < 1 - m := by linarith
  have hmne : m ≠ 0 := ne_of_gt hm0
  have h1mne : (1 : ℝ) - m ≠ 0 := ne_of_gt h1m
  have htne : t ≠ 0 := ne_of_gt ht0
  have h1mt : (0:ℝ) < 1 - m - t := by linarith
  have h1mtne : (1 : ℝ) - m - t ≠ 0 := ne_of_gt h1mt
  have hs : m + (1 - 2 * m - t) = 1 - m - t := by ring
  have hs' : 1 - m - (1 - 2 * m - t) = m + t := by ring
  rcases eq_or_ne (1 - 2 * m - t) 0 with hs0 | hs0
  · 
    have ht : t = 1 - 2 * m := by linarith
    rw [ht]
    have hG : Gfun m (1 - 2 * m) = gfun m := by
      rw [Gfun_at_critical hm0 hm, hg]
    rw [hG]
    ring
  · 
    have hdiff : klDiv m t - klDiv m (1 - 2 * m - t)
        = (t - (1 - 2 * m - t)) * Real.log ((1 - m) / m) := by
      have hmt : 0 < m + t := by linarith
      have hmtne : m + t ≠ 0 := ne_of_gt hmt
      unfold klDiv
      rw [hs, hs']
      rw [Real.log_div hmtne hmne, Real.log_div h1mtne h1mne,
        Real.log_div h1mtne hmne, Real.log_div hmtne h1mne, Real.log_div h1mne hmne]
      ring
    have hL' : t ^ 2 * Gfun m t = klDiv m t := by
      unfold Gfun
      have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 htne
      field_simp
    have hR' : (1 - 2 * m - t) ^ 2 * Gfun m (1 - 2 * m - t) = klDiv m (1 - 2 * m - t) := by
      unfold Gfun
      have hs2 : (1 - 2 * m - t) ^ 2 ≠ 0 := pow_ne_zero 2 hs0
      field_simp
    have he : t ^ 2 * gfun m - (1 - 2 * m - t) ^ 2 * gfun m
        = (t - (1 - 2 * m - t)) * Real.log ((1 - m) / m) := by
      rw [hg]
      have hts : t + (1 - 2 * m - t) = 1 - 2 * m := by ring
      have hsq : t ^ 2 - (1 - 2 * m - t) ^ 2 = (t - (1 - 2 * m - t)) * (1 - 2 * m) := by
        rw [← hts]; ring
      have hne : (1 : ℝ) - 2 * m ≠ 0 := by linarith
      calc t ^ 2 * (Real.log ((1 - m) / m) / (1 - 2 * m))
            - (1 - 2 * m - t) ^ 2 * (Real.log ((1 - m) / m) / (1 - 2 * m))
          = (t ^ 2 - (1 - 2 * m - t) ^ 2) * (Real.log ((1 - m) / m) / (1 - 2 * m)) := by ring
        _ = ((t - (1 - 2 * m - t)) * (1 - 2 * m)) * (Real.log ((1 - m) / m) / (1 - 2 * m)) := by
              rw [hsq]
        _ = (t - (1 - 2 * m - t)) * Real.log ((1 - m) / m) := by
              field_simp
    calc t ^ 2 * (Gfun m t - gfun m)
        = t ^ 2 * Gfun m t - t ^ 2 * gfun m := by ring
      _ = (1 - 2 * m - t) ^ 2 * Gfun m (1 - 2 * m - t)
            - (1 - 2 * m - t) ^ 2 * gfun m := by
          rw [hL', hR']
          linarith [hdiff, he]
      _ = (1 - 2 * m - t) ^ 2 * (Gfun m (1 - 2 * m - t) - gfun m) := by ring

end

end Hoeffding

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Hoeffding

noncomputable section

lemma hasSum_log_one_add {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ => (-1 : ℝ) ^ n * x ^ (n + 1) / (n + 1)) (Real.log (1 + x)) := by
  have h := (Real.hasSum_pow_div_log_of_abs_lt_one (x := -x) (by simpa using hx)).neg
  have h' : HasSum (fun n : ℕ => -((-x) ^ (n + 1) / (n + 1))) (Real.log (1 + x)) := by
    simpa using h
  refine h'.congr_fun (fun n => ?_)
  have key : -((-x) ^ (n + 1)) = (-1 : ℝ) ^ n * x ^ (n + 1) := by
    rw [neg_pow, show (-1 : ℝ) ^ (n + 1) = (-1) ^ n * (-1) by rw [pow_succ]]
    ring
  rw [show -((-x) ^ (n + 1) / ((n : ℝ) + 1)) = -((-x) ^ (n + 1)) / ((n : ℝ) + 1) by ring]
  rw [key]

def Gseries (μ t : ℝ) (n : ℕ) : ℝ :=
  t ^ n / (((n : ℝ) + 1) * ((n : ℝ) + 2)) *
    (1 / (1 - μ) ^ (n + 1) + (-1 : ℝ) ^ (n + 2) / μ ^ (n + 1))

theorem Gfun_hasSum {μ t : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (ht0 : 0 < t)
    (htμ : t < μ) (ht1 : t < 1 - μ) :
    HasSum (fun n => Gseries μ t n) (Gfun μ t) := by
  set x : ℝ := t / μ with hx
  set y : ℝ := t / (1 - μ) with hy
  have hμ0' : μ ≠ 0 := ne_of_gt hμ0
  have h1μ : 0 < 1 - μ := by linarith
  have h1μ' : (1 : ℝ) - μ ≠ 0 := ne_of_gt h1μ
  have ht0' : t ≠ 0 := ne_of_gt ht0
  have hx_abs : |x| < 1 := by
    rw [hx, abs_lt]
    constructor
    · rw [lt_div_iff₀ hμ0]; linarith
    · rw [div_lt_one hμ0]; linarith
  have hy_abs : |y| < 1 := by
    rw [hy, abs_lt]
    constructor
    · rw [lt_div_iff₀ h1μ]; linarith
    · rw [div_lt_one h1μ]; linarith
  
  have hlogx := hasSum_log_one_add hx_abs
  have hlogy := Real.hasSum_pow_div_log_of_abs_lt_one (x := y) hy_abs
  
  set s1 : ℕ → ℝ := fun n =>
    μ * ((-1 : ℝ) ^ n * x ^ (n + 1) / (n + 1)) - (1 - μ) * (y ^ (n + 1) / (n + 1)) with hs1
  
  set s2 : ℕ → ℝ := fun n =>
    t * ((-1 : ℝ) ^ n * x ^ (n + 1) / (n + 1)) + t * (y ^ (n + 1) / (n + 1)) with hs2
  have hs1_sum : HasSum s1 (μ * Real.log (1 + x) - (1 - μ) * (-Real.log (1 - y))) :=
    (hlogx.mul_left μ).sub (hlogy.mul_left (1 - μ))
  have hs2_sum : HasSum s2 (t * Real.log (1 + x) + t * (-Real.log (1 - y))) :=
    (hlogx.mul_left t).add (hlogy.mul_left t)
  
  have hargx : (μ + t) / μ = 1 + x := by
    rw [hx]
    field_simp
  have hargy : (1 - μ - t) / (1 - μ) = 1 - y := by
    rw [hy]
    field_simp
  have hsum_eq : μ * Real.log (1 + x) - (1 - μ) * (-Real.log (1 - y))
      + (t * Real.log (1 + x) + t * (-Real.log (1 - y))) = klDiv μ t := by
    rw [klDiv, hargx, hargy]
    ring
  have htotal : HasSum (fun n => s1 n + s2 n) (klDiv μ t) := by
    have h := hs1_sum.add hs2_sum
    rw [← hsum_eq]
    exact h
  
  have hs1_zero : s1 0 = 0 := by
    simp only [hs1, pow_one, mul_one, Nat.cast_zero, zero_add, pow_zero, sub_zero, one_div]
    rw [hx, hy]
    field_simp
    ring
  have hs1_shift : HasSum (fun n => s1 (n + 1)) (μ * Real.log (1 + x) - (1 - μ) * (-Real.log (1 - y))) := by
    have h := (hasSum_nat_add_iff' (f := s1) 1).mpr hs1_sum
    simpa [hs1_zero] using h
  have hcomb : HasSum (fun n => s1 (n + 1) + s2 n)
      (μ * Real.log (1 + x) - (1 - μ) * (-Real.log (1 - y))
        + (t * Real.log (1 + x) + t * (-Real.log (1 - y)))) :=
    hs1_shift.add hs2_sum
  
  have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht0'
  have hdiv : HasSum (fun n => (s1 (n + 1) + s2 n) / t ^ 2)
      ((μ * Real.log (1 + x) - (1 - μ) * (-Real.log (1 - y))
        + (t * Real.log (1 + x) + t * (-Real.log (1 - y)))) / t ^ 2) :=
    hcomb.div_const (t ^ 2)
  
  have hcoef : ∀ n : ℕ, (s1 (n + 1) + s2 n) / t ^ 2 = Gseries μ t n := by
    intro n
    simp only [hs1, hs2, hx, hy, Gseries]
    have e : n + 1 + 1 = n + 2 := by ring
    rw [e]
    push_cast
    rw [div_pow, div_pow, div_pow, div_pow]
    field_simp
    ring_nf
  
  have hsum_eq2 : (μ * Real.log (1 + x) - (1 - μ) * (-Real.log (1 - y))
        + (t * Real.log (1 + x) + t * (-Real.log (1 - y)))) / t ^ 2 = Gfun μ t := by
    rw [hsum_eq, Gfun]
  rw [← hsum_eq2]
  exact hdiv.congr_fun (fun n => (hcoef n).symm)

end

end Hoeffding

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Hoeffding

noncomputable section

lemma Gseries_zero_eq_gfun {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hμge : 1 / 2 ≤ μ)
    (t : ℝ) : Gseries μ t 0 = gfun μ := by
  have h1μ : (1 : ℝ) - μ ≠ 0 := ne_of_gt (by linarith)
  have hμ0' : μ ≠ 0 := ne_of_gt hμ0
  unfold Gseries gfun
  simp only [pow_zero, Nat.cast_zero, zero_add, one_mul]
  rw [if_neg (not_lt.mpr hμge)]
  norm_num
  field_simp
  ring

lemma Gseries_succ_nonneg {μ t : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hμge : 1 / 2 ≤ μ)
    (ht0 : 0 < t) (n : ℕ) : 0 ≤ Gseries μ t (n + 1) := by
  have h1μ : 0 < 1 - μ := by linarith
  have hle : 1 - μ ≤ μ := by linarith
  have hpowpos : 0 < (1 - μ) ^ (n + 2) := pow_pos h1μ _
  have hμpowpos : 0 < μ ^ (n + 2) := pow_pos hμ0 _
  have hpowle : (1 - μ) ^ (n + 2) ≤ μ ^ (n + 2) :=
    pow_le_pow_left₀ h1μ.le hle _
  have hinv : 1 / μ ^ (n + 2) ≤ 1 / (1 - μ) ^ (n + 2) :=
    one_div_le_one_div_of_le hpowpos hpowle
  
  have hbracket : 0 ≤ 1 / (1 - μ) ^ (n + 2) + (-1 : ℝ) ^ (n + 3) / μ ^ (n + 2) := by
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · 
      have hodd : Odd (n + 3) := by
        rw [hk]; exact ⟨k + 1, by ring⟩
      rw [hodd.neg_one_pow]
      have hrew : 1 / (1 - μ) ^ (n + 2) + -1 / μ ^ (n + 2)
          = 1 / (1 - μ) ^ (n + 2) - 1 / μ ^ (n + 2) := by ring
      rw [hrew]
      linarith
    · 
      have heven : Even (n + 3) := by
        rw [hk]; exact ⟨k + 2, by ring⟩
      rw [heven.neg_one_pow]
      positivity
  
  unfold Gseries
  have hfac : 0 ≤ t ^ (n + 1) / (((n : ℝ) + 1 + 1) * ((n : ℝ) + 1 + 2)) := by positivity
  have heq : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
  have heq2 : ((n + 1 : ℕ) : ℝ) + 2 = (n : ℝ) + 3 := by push_cast; ring
  rw [show ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 by push_cast; ring,
    show ((n + 1 : ℕ) : ℝ) + 2 = (n : ℝ) + 3 by push_cast; ring]
  rw [show (n + 1 + 1 : ℕ) = n + 2 by ring]
  have hge : 0 ≤ t ^ (n + 1) / (((n : ℝ) + 2) * ((n : ℝ) + 3)) := by positivity
  have hbr : 0 ≤ 1 / (1 - μ) ^ (n + 2) + (-1 : ℝ) ^ (n + 1 + 2) / μ ^ (n + 2) := by
    simpa [show n + 1 + 2 = n + 3 by ring] using hbracket
  exact mul_nonneg hge hbr

theorem Gfun_sub_gfun_ge {μ t : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hμge : 1 / 2 ≤ μ)
    (ht0 : 0 < t) (ht1 : t < 1 - μ) :
    (2 * μ - 1) * t / (6 * μ ^ 2 * (1 - μ) ^ 2) ≤ Gfun μ t - gfun μ := by
  have h1μ : 0 < 1 - μ := by linarith
  have htμ : t < μ := by linarith
  have hG := Gfun_hasSum hμ0 hμ1 ht0 htμ ht1
  
  have hshift : HasSum (fun n => Gseries μ t (n + 1)) (Gfun μ t - Gseries μ t 0) := by
    have := (hasSum_nat_add_iff' (f := Gseries μ t) 1).mpr hG
    simpa using this
  have hnn : ∀ n, 0 ≤ Gseries μ t (n + 1) := fun n => Gseries_succ_nonneg hμ0 hμ1 hμge ht0 n
  have hsummable : Summable (fun n => Gseries μ t (n + 1)) := hshift.summable
  
  have hfirst : Gseries μ t 1 ≤ ∑' n, Gseries μ t (n + 1) := by
    have h := hsummable.sum_le_tsum (Finset.range 1) (fun i hi => hnn i)
    simpa using h
  have htsum_eq : (∑' n, Gseries μ t (n + 1)) = Gfun μ t - Gseries μ t 0 := hshift.tsum_eq
  
  have hval : Gseries μ t 1 = (2 * μ - 1) * t / (6 * μ ^ 2 * (1 - μ) ^ 2) := by
    have h1μ' : (1 : ℝ) - μ ≠ 0 := ne_of_gt h1μ
    have hμ0' : μ ≠ 0 := ne_of_gt hμ0
    unfold Gseries
    norm_num
    field_simp
    ring
  rw [Gseries_zero_eq_gfun hμ0 hμ1 hμge t] at htsum_eq
  rw [hval] at hfirst
  linarith

def A1fun (μ t : ℝ) (n : ℕ) : ℝ := Real.exp (-(n : ℝ) * t ^ 2 * Gfun μ t)

def A2fun (μ t : ℝ) (n : ℕ) : ℝ := Real.exp (-(n : ℝ) * t ^ 2 * gfun μ)

theorem A1A2_ratio_le {μ t : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hμge : 1 / 2 ≤ μ)
    (ht0 : 0 < t) (ht1 : t < 1 - μ) {n : ℕ} (hn : 0 ≤ (n : ℝ)) :
    A1fun μ t n / A2fun μ t n
      ≤ Real.exp (-(n : ℝ) * t ^ 3 * (2 * μ - 1) / (6 * μ ^ 2 * (1 - μ) ^ 2)) := by
  have hge := Gfun_sub_gfun_ge hμ0 hμ1 hμge ht0 ht1
  have h2μ : 0 ≤ 2 * μ - 1 := by linarith
  have h1μ : 0 < 1 - μ := by linarith
  have hden : 0 < 6 * μ ^ 2 * (1 - μ) ^ 2 := by positivity
  have ht2 : 0 < t ^ 2 := pow_pos ht0 2
  
  have hratio : A1fun μ t n / A2fun μ t n
      = Real.exp (-(n : ℝ) * t ^ 2 * (Gfun μ t - gfun μ)) := by
    unfold A1fun A2fun
    rw [← Real.exp_sub]
    congr 1
    ring
  rw [hratio]
  apply Real.exp_le_exp.mpr
  
  have hstep : (2 * μ - 1) * t / (6 * μ ^ 2 * (1 - μ) ^ 2) ≤ Gfun μ t - gfun μ := hge
  have hcoef : 0 ≤ (n : ℝ) * t ^ 2 := mul_nonneg hn ht2.le
  have hmul := mul_le_mul_of_nonneg_left hstep hcoef
  have hrw : (n : ℝ) * t ^ 2 * ((2 * μ - 1) * t / (6 * μ ^ 2 * (1 - μ) ^ 2))
      = (n : ℝ) * t ^ 3 * (2 * μ - 1) / (6 * μ ^ 2 * (1 - μ) ^ 2) := by
    field_simp
  rw [hrw] at hmul
  have hneg := neg_le_neg hmul
  rw [show -(↑n * t ^ 2 * (Gfun μ t - gfun μ))
      = -(↑n) * t ^ 2 * (Gfun μ t - gfun μ) by ring,
    show -(↑n * t ^ 3 * (2 * μ - 1) / (6 * μ ^ 2 * (1 - μ) ^ 2))
      = -(↑n) * t ^ 3 * (2 * μ - 1) / (6 * μ ^ 2 * (1 - μ) ^ 2) by ring] at hneg
  exact hneg

lemma Gseries_succ_le_geom {μ t : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hμge : 1 / 2 ≤ μ)
    (ht0 : 0 < t) (k : ℕ) :
    Gseries μ t (k + 1)
      ≤ 2 * t ^ (k + 1) / (((k : ℝ) + 2) * ((k : ℝ) + 3) * (1 - μ) ^ (k + 2)) := by
  have h1μ : 0 < 1 - μ := by linarith
  have hle : 1 - μ ≤ μ := by linarith
  have hbase : 0 < (1 - μ) ^ (k + 2) := pow_pos h1μ _
  have hμbase : 0 < μ ^ (k + 2) := pow_pos hμ0 _
  have hinv : 1 / μ ^ (k + 2) ≤ 1 / (1 - μ) ^ (k + 2) :=
    one_div_le_one_div_of_le hbase (pow_le_pow_left₀ h1μ.le hle _)
  
  have hbracket : 1 / (1 - μ) ^ (k + 2) + (-1 : ℝ) ^ (k + 1 + 2) / μ ^ (k + 2)
      ≤ 2 * (1 / (1 - μ) ^ (k + 2)) := by
    rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
    · 
      have hodd : Odd (k + 1 + 2) := by
        rw [show k + 1 + 2 = k + 3 by ring, hm]
        exact ⟨m + 1, by ring⟩
      rw [hodd.neg_one_pow]
      have hpos : 0 < 1 / μ ^ (k + 2) := by positivity
      have hrew : 1 / (1 - μ) ^ (k + 2) + -1 / μ ^ (k + 2)
          = 1 / (1 - μ) ^ (k + 2) - 1 / μ ^ (k + 2) := by ring
      rw [hrew]
      linarith
    · 
      have heven : Even (k + 1 + 2) := by
        rw [show k + 1 + 2 = k + 3 by ring, hm]
        exact ⟨m + 2, by ring⟩
      rw [heven.neg_one_pow]
      linarith
  
  unfold Gseries
  rw [show ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 by push_cast; ring,
    show ((k + 1 : ℕ) : ℝ) + 2 = (k : ℝ) + 3 by push_cast; ring,
    show k + 1 + 1 = k + 2 by ring]
  have hfac : 0 ≤ t ^ (k + 1) / (((k : ℝ) + 2) * ((k : ℝ) + 3)) := by positivity
  calc t ^ (k + 1) / (((k : ℝ) + 2) * ((k : ℝ) + 3)) *
        (1 / (1 - μ) ^ (k + 2) + (-1 : ℝ) ^ (k + 1 + 2) / μ ^ (k + 2))
      ≤ t ^ (k + 1) / (((k : ℝ) + 2) * ((k : ℝ) + 3)) *
          (2 * (1 / (1 - μ) ^ (k + 2))) := by
        exact mul_le_mul_of_nonneg_left hbracket hfac
    _ = 2 * t ^ (k + 1) / (((k : ℝ) + 2) * ((k : ℝ) + 3) * (1 - μ) ^ (k + 2)) := by
        field_simp

lemma Gseries_succ_le_geom2 {μ t : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hμge : 1 / 2 ≤ μ)
    (ht0 : 0 < t) (k : ℕ) :
    Gseries μ t (k + 1) ≤ t ^ (k + 1) / (3 * (1 - μ) ^ (k + 2)) := by
  have h1μ : 0 < 1 - μ := by linarith
  have h := Gseries_succ_le_geom hμ0 hμ1 hμge ht0 k
  have htpow : 0 ≤ t ^ (k + 1) := by positivity
  have hpowd : 0 < (1 - μ) ^ (k + 2) := pow_pos h1μ _
  have hD : 0 < ((k : ℝ) + 2) * ((k : ℝ) + 3) := by positivity
  have hD6 : 6 ≤ ((k : ℝ) + 2) * ((k : ℝ) + 3) := by
    have hk0 : (0:ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith [hk0]
  have key : 2 * t ^ (k + 1) / (((k : ℝ) + 2) * ((k : ℝ) + 3) * (1 - μ) ^ (k + 2))
      ≤ t ^ (k + 1) / (3 * (1 - μ) ^ (k + 2)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h0 : 0 ≤ t ^ (k + 1) * (1 - μ) ^ (k + 2) := mul_nonneg htpow hpowd.le
    have hm := mul_le_mul_of_nonneg_left hD6 h0
    nlinarith [hm]
  linarith

theorem Gfun_sub_gfun_le {μ t : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hμge : 1 / 2 ≤ μ)
    (ht0 : 0 < t) (ht1 : t < 1 - μ) :
    Gfun μ t - gfun μ ≤ t / (3 * (1 - μ) * (1 - μ - t)) := by
  have h1μ : 0 < 1 - μ := by linarith
  have htμ : t < μ := by linarith
  have hG := Gfun_hasSum hμ0 hμ1 ht0 htμ ht1
  have hshift : HasSum (fun k => Gseries μ t (k + 1)) (Gfun μ t - Gseries μ t 0) := by
    have := (hasSum_nat_add_iff' (f := Gseries μ t) 1).mpr hG
    simpa using this
  rw [Gseries_zero_eq_gfun hμ0 hμ1 hμge t] at hshift
  set q : ℝ := t / (1 - μ) with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by
    rw [hq, div_lt_one h1μ]
    linarith
  set c : ℝ := t / (3 * (1 - μ) ^ 2) with hc
  have hgeom : HasSum (fun k => q ^ k) (1 - q)⁻¹ := hasSum_geometric_of_lt_one hq0 hq1
  have hC : HasSum (fun k => c * q ^ k) (c * (1 - q)⁻¹) := hgeom.mul_left c
  have hcmp : ∀ k, Gseries μ t (k + 1) ≤ c * q ^ k := by
    intro k
    have hle := Gseries_succ_le_geom2 hμ0 hμ1 hμge ht0 k
    have heq : t ^ (k + 1) / (3 * (1 - μ) ^ (k + 2)) = c * q ^ k := by
      rw [hc, hq]
      have ht1' : t ^ (k + 1) = t * t ^ k := by rw [pow_succ']
      have hd1 : (1 - μ) ^ (k + 2) = (1 - μ) ^ 2 * (1 - μ) ^ k := by
        rw [show k + 2 = 2 + k by ring, pow_add]
      rw [ht1', hd1, div_pow]
      field_simp
    rwa [heq] at hle
  have hsumm_f : Summable (fun k => Gseries μ t (k + 1)) := hshift.summable
  have hsumm_g : Summable (fun k => c * q ^ k) := hC.summable
  have hle := hsumm_f.tsum_le_tsum hcmp hsumm_g
  have htsum_f : (∑' k, Gseries μ t (k + 1)) = Gfun μ t - gfun μ := hshift.tsum_eq
  have htsum_g : (∑' k, c * q ^ k) = c * (1 - q)⁻¹ := hC.tsum_eq
  rw [htsum_f, htsum_g] at hle
  have hval : c * (1 - q)⁻¹ = t / (3 * (1 - μ) * (1 - μ - t)) := by
    rw [hc, hq]
    field_simp
  rwa [hval] at hle

theorem A1A2_ratio_ge {μ t : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hμge : 1 / 2 ≤ μ)
    (ht0 : 0 < t) (ht1 : t < 1 - μ) {n : ℕ} (hn : 0 ≤ (n : ℝ)) :
    Real.exp (-(n : ℝ) * t ^ 3 / (3 * (1 - μ) * (1 - μ - t)))
      ≤ A1fun μ t n / A2fun μ t n := by
  have hle := Gfun_sub_gfun_le hμ0 hμ1 hμge ht0 ht1
  have h1μ : 0 < 1 - μ := by linarith
  have ht2 : 0 < t ^ 2 := pow_pos ht0 2
  have hratio : A1fun μ t n / A2fun μ t n
      = Real.exp (-(n : ℝ) * t ^ 2 * (Gfun μ t - gfun μ)) := by
    unfold A1fun A2fun
    rw [← Real.exp_sub]
    congr 1
    ring
  rw [hratio]
  apply Real.exp_le_exp.mpr
  have hcoef : 0 ≤ (n : ℝ) * t ^ 2 := mul_nonneg hn ht2.le
  have hmul := mul_le_mul_of_nonneg_left hle hcoef
  have hrw : (n : ℝ) * t ^ 2 * (t / (3 * (1 - μ) * (1 - μ - t)))
      = (n : ℝ) * t ^ 3 / (3 * (1 - μ) * (1 - μ - t)) := by
    field_simp
  rw [hrw] at hmul
  have hneg := neg_le_neg hmul
  rw [show -(↑n * t ^ 2 * (Gfun μ t - gfun μ))
      = -(↑n) * t ^ 2 * (Gfun μ t - gfun μ) by ring,
    show -(↑n * t ^ 3 / (3 * (1 - μ) * (1 - μ - t)))
      = -(↑n) * t ^ 3 / (3 * (1 - μ) * (1 - μ - t)) by ring] at hneg
  exact hneg

end

end Hoeffding

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Hoeffding

noncomputable section

lemma Gseries_half_eq (t : ℝ) (n : ℕ) :
    Gseries (1 / 2) t n
      = 2 ^ (n + 1) * t ^ n / (((n : ℝ) + 1) * ((n : ℝ) + 2)) * (1 + (-1 : ℝ) ^ (n + 2)) := by
  unfold Gseries
  have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h1]
  have h2 : (1:ℝ) / (1 / 2 : ℝ) ^ (n + 1) = 2 ^ (n + 1) := by
    rw [one_div, show (1/2:ℝ) = 2⁻¹ by norm_num, ← inv_pow, inv_inv]
  rw [h2, show (-1 : ℝ) ^ (n+2) / (1/2:ℝ)^(n+1) = (-1)^(n+2) * (1/(1/2:ℝ)^(n+1)) by ring]
  rw [h2]
  field_simp

lemma Gseries_half_odd (t : ℝ) (j : ℕ) : Gseries (1 / 2) t (2 * j + 1) = 0 := by
  rw [Gseries_half_eq]
  have hodd : Odd (2 * j + 1 + 2) := ⟨j + 1, by ring⟩
  rw [hodd.neg_one_pow]
  ring

lemma Gseries_half_even_eq (t : ℝ) (j : ℕ) :
    Gseries (1 / 2) t (2 * j + 2)
      = 16 * t ^ 2 * (4 * t ^ 2) ^ j / (((2 * j + 3 : ℕ) : ℝ) * ((2 * j + 4 : ℕ) : ℝ)) := by
  rw [Gseries_half_eq]
  have heven : Even (2 * j + 2 + 2) := ⟨j + 2, by ring⟩
  rw [heven.neg_one_pow]
  have htpow : t ^ (2 * j + 2) = t ^ 2 * (t ^ 2) ^ j := by
    rw [show 2 * j + 2 = 2 + 2 * j by ring, pow_add, pow_mul]
  have h4 : (4 * t ^ 2) ^ j = 4 ^ j * (t ^ 2) ^ j := mul_pow 4 (t ^ 2) j
  have h2pow : (2 : ℝ) ^ (2 * j + 2 + 1) = 8 * 4 ^ j := by
    rw [show 2 * j + 2 + 1 = 2 * j + 3 by ring, pow_add, pow_mul]
    norm_num
    ring
  have hD : ((2 * j + 2 : ℕ) : ℝ) + 1 = ((2 * j + 3 : ℕ) : ℝ) := by push_cast; ring
  have hD2 : ((2 * j + 2 : ℕ) : ℝ) + 2 = ((2 * j + 4 : ℕ) : ℝ) := by push_cast; ring
  rw [htpow, h4, h2pow, hD, hD2]
  field_simp
  ring

lemma Gseries_half_even_le {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 2) (j : ℕ) :
    0 ≤ Gseries (1 / 2) t (2 * j + 2)
      ∧ Gseries (1 / 2) t (2 * j + 2) ≤ (4 / 3) * t ^ 2 * (4 * t ^ 2) ^ j := by
  have h4 : 0 < 4 * t ^ 2 := by positivity
  have ht2 : 0 < t ^ 2 := pow_pos ht0 2
  rw [Gseries_half_even_eq]
  have hDpos : 0 < (((2 * j + 3 : ℕ) : ℝ) * ((2 * j + 4 : ℕ) : ℝ)) := by positivity
  have hD12 : 12 ≤ (((2 * j + 3 : ℕ) : ℝ) * ((2 * j + 4 : ℕ) : ℝ)) := by
    have hj : (0:ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    push_cast
    nlinarith
  have hnum : 0 ≤ 16 * t ^ 2 * (4 * t ^ 2) ^ j := by positivity
  constructor
  · positivity
  · rw [div_le_iff₀ hDpos]
    nlinarith [hD12, hnum, ht2, h4, pow_nonneg h4.le j]

lemma A1A2_ratio_eq (μ t : ℝ) (n : ℕ) :
    A1fun μ t n / A2fun μ t n
      = Real.exp (-(n : ℝ) * t ^ 2 * (Gfun μ t - gfun μ)) := by
  unfold A1fun A2fun
  rw [← Real.exp_sub]
  congr 1
  ring

lemma A1A2_le_exp {μ t : ℝ} {n : ℕ} {L : ℝ} (hL : L ≤ Gfun μ t - gfun μ)
    (hn : 0 ≤ (n : ℝ)) :
    A1fun μ t n / A2fun μ t n ≤ Real.exp (-(n : ℝ) * t ^ 2 * L) := by
  rw [A1A2_ratio_eq]
  apply Real.exp_le_exp.mpr
  have hcoef : 0 ≤ (n : ℝ) * t ^ 2 := mul_nonneg hn (sq_nonneg t)
  have hmul := mul_le_mul_of_nonneg_left hL hcoef
  have hneg := neg_le_neg hmul
  simpa [mul_assoc] using hneg

lemma A1A2_ge_exp {μ t : ℝ} {n : ℕ} {U : ℝ} (hU : Gfun μ t - gfun μ ≤ U)
    (hn : 0 ≤ (n : ℝ)) :
    Real.exp (-(n : ℝ) * t ^ 2 * U) ≤ A1fun μ t n / A2fun μ t n := by
  rw [A1A2_ratio_eq]
  apply Real.exp_le_exp.mpr
  have hcoef : 0 ≤ (n : ℝ) * t ^ 2 := mul_nonneg hn (sq_nonneg t)
  have hmul := mul_le_mul_of_nonneg_left hU hcoef
  have hneg := neg_le_neg hmul
  simpa [mul_assoc] using hneg

theorem Gfun_half_sub_bounds {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 2) :
    4 * t ^ 2 / 3 ≤ Gfun (1 / 2) t - gfun (1 / 2)
      ∧ Gfun (1 / 2) t - gfun (1 / 2) ≤ (4 / 3) * t ^ 2 / (1 - 4 * t ^ 2) := by
  have h4lt : 4 * t ^ 2 < 1 := by nlinarith [ht0, ht1]
  have hG : HasSum (fun n => Gseries (1 / 2) t n) (Gfun (1 / 2) t) :=
    Gfun_hasSum (μ := 1/2) (t := t) (by norm_num) (by norm_num) ht0 (by linarith) (by linarith)
  have h0 : Gseries (1 / 2) t 0 = gfun (1 / 2) :=
    Gseries_zero_eq_gfun (μ := 1/2) (t := t) (by norm_num) (by norm_num) (by norm_num)
  have hshift : HasSum (fun k => Gseries (1 / 2) t (k + 1)) (Gfun (1 / 2) t - gfun (1 / 2)) := by
    have := (hasSum_nat_add_iff' (f := Gseries (1/2) t) 1).mpr hG
    rw [Finset.sum_range_one] at this
    rwa [h0] at this
  set f : ℕ → ℝ := fun k => Gseries (1 / 2) t (k + 1) with hf
  have heven : ∀ j, f (2 * j) = 0 := by
    intro j
    rw [hf]
    exact Gseries_half_odd t j
  have hodd_summable : Summable (fun j => f (2 * j + 1)) :=
    hshift.summable.comp_injective (i := fun j : ℕ => 2 * j + 1)
      (by intro a b h; simp only at h; omega)
  have heven_summable : Summable (fun j => f (2 * j)) :=
    hshift.summable.comp_injective (i := fun j : ℕ => 2 * j)
      (by intro a b h; simp only at h; omega)
  have heven_has : HasSum (fun j => f (2 * j)) 0 := by
    have h := heven_summable.hasSum
    rw [show (∑' j, f (2 * j)) = 0 by simp [heven]] at h
    exact h
  have hcomb : HasSum f (0 + ∑' j, f (2 * j + 1)) := heven_has.even_add_odd hodd_summable.hasSum
  have huniq := hcomb.unique hshift
  have htsum : (∑' j, f (2 * j + 1)) = Gfun (1 / 2) t - gfun (1 / 2) := by
    rw [zero_add] at huniq
    exact huniq
  have hodd_has : HasSum (fun j => f (2 * j + 1)) (Gfun (1 / 2) t - gfun (1 / 2)) := by
    rw [← htsum]
    exact hodd_summable.hasSum
  have hodd_val : ∀ j, f (2 * j + 1) = Gseries (1 / 2) t (2 * j + 2) := by
    intro j
    rw [hf]
  have hodd_nonneg : ∀ j, 0 ≤ f (2 * j + 1) := by
    intro j
    rw [hodd_val j]
    exact (Gseries_half_even_le ht0 ht1 j).1
  have hodd_bound : ∀ j, f (2 * j + 1) ≤ (4 / 3) * t ^ 2 * (4 * t ^ 2) ^ j := by
    intro j
    rw [hodd_val j]
    exact (Gseries_half_even_le ht0 ht1 j).2
  constructor
  · have hle := hodd_summable.sum_le_tsum (Finset.range 1) (fun i _ => hodd_nonneg i)
    have hfirst : f (2 * 0 + 1) = 4 * t ^ 2 / 3 := by
      rw [hodd_val 0, Gseries_half_even_eq]
      norm_num
      field_simp
      ring
    rw [hodd_has.tsum_eq, Finset.sum_range_one, hfirst] at hle
    exact hle
  · have hgeom : HasSum (fun j => (4 * t ^ 2) ^ j) (1 - 4 * t ^ 2)⁻¹ :=
      hasSum_geometric_of_lt_one (by positivity) h4lt
    have hmaj : HasSum (fun j => (4 / 3) * t ^ 2 * (4 * t ^ 2) ^ j)
        ((4 / 3) * t ^ 2 * (1 - 4 * t ^ 2)⁻¹) := hgeom.mul_left _
    have hle := hodd_summable.tsum_le_tsum hodd_bound hmaj.summable
    rw [hodd_has.tsum_eq, hmaj.tsum_eq] at hle
    calc Gfun (1 / 2) t - gfun (1 / 2) ≤ (4 / 3) * t ^ 2 * (1 - 4 * t ^ 2)⁻¹ := hle
      _ = (4 / 3) * t ^ 2 / (1 - 4 * t ^ 2) := by rw [div_eq_mul_inv]; ring

theorem A1A2_half_ratio_le {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 2) {n : ℕ}
    (hn : 0 ≤ (n : ℝ)) :
    A1fun (1 / 2) t n / A2fun (1 / 2) t n ≤ Real.exp (-(n : ℝ) * (4 * t ^ 4 / 3)) := by
  have h := A1A2_le_exp (μ := 1/2) (t := t) (n := n) (L := 4 * t ^ 2 / 3)
    (Gfun_half_sub_bounds ht0 ht1).1 hn
  rwa [show -(↑n) * t ^ 2 * (4 * t ^ 2 / 3) = -(↑n) * (4 * t ^ 4 / 3) by ring] at h

theorem A1A2_half_ratio_ge {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 2) {n : ℕ}
    (hn : 0 ≤ (n : ℝ)) :
    Real.exp (-(n : ℝ) * (4 * t ^ 4 / (3 * (1 - 4 * t ^ 2))))
      ≤ A1fun (1 / 2) t n / A2fun (1 / 2) t n := by
  have h := A1A2_ge_exp (μ := 1/2) (t := t) (n := n)
    (U := (4 / 3) * t ^ 2 / (1 - 4 * t ^ 2)) (Gfun_half_sub_bounds ht0 ht1).2 hn
  rwa [show -(↑n) * t ^ 2 * ((4 / 3) * t ^ 2 / (1 - 4 * t ^ 2))
      = -(↑n) * (4 * t ^ 4 / (3 * (1 - 4 * t ^ 2))) by
    field_simp] at h

end

end Hoeffding

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Hoeffding

noncomputable section

lemma log_ge_one_sub_inv {x : ℝ} (hx : 0 < x) : 1 - 1 / x ≤ Real.log x := by
  have h := Real.log_le_sub_one_of_pos (one_div_pos.mpr hx)
  rw [one_div, Real.log_inv] at h
  rw [one_div]
  linarith

lemma log_gt_one_sub_inv {x : ℝ} (hx : 0 < x) (hne : x ≠ 1) : 1 - 1 / x < Real.log x := by
  have h := Real.log_lt_sub_one_of_pos (one_div_pos.mpr hx) ?_
  · rw [one_div, Real.log_inv] at h
    rw [one_div]
    linarith
  · rw [one_div]
    intro h
    apply hne
    field_simp at h
    linarith

theorem Gfun_lt_inv {μ s : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hs0 : 0 < s) (hs1 : s < 1 - μ) :
    Gfun μ s < 1 / (μ * (1 - μ)) := by
  have h1μ : 0 < 1 - μ := by linarith
  have h1 : 1 + s / μ = (μ + s) / μ := by field_simp
  have h2 : 1 - s / (1 - μ) = (1 - μ - s) / (1 - μ) := by field_simp
  have hla : Real.log ((μ + s) / μ) < s / μ := by
    rw [← h1]
    have hspos : 0 < s / μ := by positivity
    have hpos : 0 < 1 + s / μ := by positivity
    have hne : 1 + s / μ ≠ 1 := by linarith
    have h := Real.log_lt_sub_one_of_pos hpos hne
    have hrew : 1 + s / μ - 1 = s / μ := by ring
    rw [hrew] at h
    exact h
  have hlb : Real.log ((1 - μ - s) / (1 - μ)) < -s / (1 - μ) := by
    rw [← h2]
    have hspos : 0 < s / (1 - μ) := by positivity
    have hpos : 0 < 1 - s / (1 - μ) := by
      rw [h2]; exact div_pos (by linarith) h1μ
    have hne : 1 - s / (1 - μ) ≠ 1 := by
      have : s / (1 - μ) ≠ 0 := by positivity
      linarith
    have h := Real.log_lt_sub_one_of_pos hpos hne
    have hrew : 1 - s / (1 - μ) - 1 = -(s / (1 - μ)) := by ring
    rw [hrew] at h
    simpa [neg_div] using h
  have hmul1 : (μ + s) * Real.log ((μ + s) / μ) < (μ + s) * (s / μ) :=
    mul_lt_mul_of_pos_left hla (by linarith)
  have hmul2 : (1 - μ - s) * Real.log ((1 - μ - s) / (1 - μ)) < (1 - μ - s) * (-s / (1 - μ)) :=
    mul_lt_mul_of_pos_left hlb (by linarith)
  have hsum : (μ + s) * Real.log ((μ + s) / μ) + (1 - μ - s) * Real.log ((1 - μ - s) / (1 - μ))
      < s ^ 2 / (μ * (1 - μ)) := by
    have hcalc : (μ + s) * (s / μ) + (1 - μ - s) * (-s / (1 - μ)) = s ^ 2 / (μ * (1 - μ)) := by
      field_simp
      ring
    linarith
  have hs2 : 0 < s ^ 2 := pow_pos hs0 2
  unfold Gfun klDiv
  rw [div_lt_iff₀ hs2]
  have htarget : (1 / (μ * (1 - μ))) * s ^ 2 = s ^ 2 / (μ * (1 - μ)) := by field_simp
  rw [htarget]
  exact hsum

theorem gfun_gt_one_sub_inv {μ : ℝ} (hμ0 : 0 < μ) (hμhalf : μ < 1 / 2) :
    1 / (1 - μ) < gfun μ := by
  have h1μ : 0 < 1 - μ := by linarith
  have hx : 0 < (1 - μ) / μ := div_pos h1μ hμ0
  have hne : (1 - μ) / μ ≠ 1 := by
    intro h
    have : 1 - μ = μ := by
      field_simp at h
      linarith
    linarith
  have hg : gfun μ = Real.log ((1 - μ) / μ) / (1 - 2 * μ) := by
    rw [gfun, if_pos hμhalf]
  rw [hg, lt_div_iff₀ (by linarith : 0 < 1 - 2 * μ)]
  have h := log_gt_one_sub_inv hx hne
  have hval : 1 - 1 / ((1 - μ) / μ) = (1 - 2 * μ) / (1 - μ) := by
    field_simp
    ring
  rw [hval] at h
  have hmul : (1 / (1 - μ)) * (1 - 2 * μ) = (1 - 2 * μ) / (1 - μ) := by field_simp
  rw [hmul]
  exact h

theorem Gfun_sub_gfun_lt {μ t : ℝ} (hμ0 : 0 < μ) (hμhalf : μ < 1 / 2) (ht0 : 0 < t)
    (ht : t < 1 - 2 * μ) :
    Gfun μ (1 - 2 * μ - t) - gfun μ < 1 / μ := by
  have hμ1 : μ < 1 := by linarith
  have h1μ : 0 < 1 - μ := by linarith
  set s := 1 - 2 * μ - t with hs
  have hs0 : 0 < s := by rw [hs]; linarith
  have hs1 : s < 1 - μ := by rw [hs]; linarith
  have hG : Gfun μ s < 1 / (μ * (1 - μ)) := Gfun_lt_inv hμ0 hμ1 hs0 hs1
  have hg : 1 / (1 - μ) < gfun μ := gfun_gt_one_sub_inv hμ0 hμhalf
  have hcalc : 1 / (μ * (1 - μ)) - 1 / (1 - μ) = 1 / μ := by
    field_simp
  linarith

theorem A1A2_ratio_gt {μ t : ℝ} (hμ0 : 0 < μ) (hμhalf : μ < 1 / 2) (ht0 : 0 < t)
    (ht : t < 1 - 2 * μ) {n : ℕ} (hn : 0 < (n : ℝ)) :
    Real.exp (-(n : ℝ) * ((1 - 2 * μ - t) ^ 2 / μ)) < A1fun μ t n / A2fun μ t n := by
  have ht1 : t < 1 - μ := by linarith
  have hsym := Gfun_symmetry (m := μ) (t := t) hμ0 hμhalf ht0 ht1
  have hlt : Gfun μ (1 - 2 * μ - t) - gfun μ < 1 / μ := Gfun_sub_gfun_lt hμ0 hμhalf ht0 ht
  set s := 1 - 2 * μ - t with hs
  have hs0 : 0 < s := by rw [hs]; linarith
  have hs2 : 0 < s ^ 2 := pow_pos hs0 2
  have hkey : t ^ 2 * (Gfun μ t - gfun μ) < s ^ 2 / μ := by
    rw [hsym]
    have hmul := mul_lt_mul_of_pos_left hlt hs2
    calc s ^ 2 * (Gfun μ s - gfun μ) < s ^ 2 * (1 / μ) := hmul
      _ = s ^ 2 / μ := by field_simp
  have hnmul := mul_lt_mul_of_pos_left hkey hn
  have hneg := neg_lt_neg hnmul
  rw [A1A2_ratio_eq]
  apply Real.exp_lt_exp.mpr
  convert hneg using 2 <;> ring

end

end Hoeffding

namespace Hoeffding

noncomputable section

theorem A1fun_half_strictly_below_A2fun
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 2)
    {n : ℕ} (hn : 0 < n) :
    A1fun (1 / 2) t n < A2fun (1 / 2) t n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hratio := A1A2_half_ratio_le ht0 ht1
    (n := n) (le_of_lt hnR)
  have hnegative : -(n : ℝ) * (4 * t ^ 4 / 3) < 0 := by
    have ht4 : 0 < t ^ 4 := pow_pos ht0 4
    nlinarith
  have hexp : Real.exp (-(n : ℝ) * (4 * t ^ 4 / 3)) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr hnegative
  have hquotient : A1fun (1 / 2) t n / A2fun (1 / 2) t n < 1 :=
    lt_of_le_of_lt hratio hexp
  exact (div_lt_iff₀ (by unfold A2fun; positivity)).mp hquotient |>.trans_eq
    (one_mul _)

end

end Hoeffding
