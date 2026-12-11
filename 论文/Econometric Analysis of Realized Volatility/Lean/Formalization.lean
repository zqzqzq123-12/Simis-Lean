import Mathlib

namespace Source_014

noncomputable def hf_n0004 (r : ℝ → ℝ) : ℝ → ℝ × ℝ := (
  fun t => (∫ u in (0:ℝ)..t, r u, ∫ u in (0:ℝ)..t, (fun x => ∫ v in (0:ℝ)..x, r v) u)
)

end Source_014

namespace Source_015

noncomputable def hf_n0005 (y : ℝ → ℝ) (Δ : ℝ) (M n : ℕ) : ℝ := (
  ∑ j ∈ Finset.Icc 1 M, (y (((n - 1 : ℕ) : ℝ) * Δ + Δ * (j : ℝ) / (M : ℝ)) - y (((n - 1 : ℕ) : ℝ) * Δ + Δ * (((j - 1 : ℕ) : ℝ) / (M : ℝ)))) ^ 2
)

end Source_015

namespace PaperExtension

def node_n0005_realizedVariance
    {Index : Type*} (observations : Finset Index)
    (returns : Index → ℝ) : ℝ :=
  ∑ i ∈ observations, (returns i) ^ 2

theorem node_n0005_realizedVariance_nonneg
    {Index : Type*} (observations : Finset Index)
    (returns : Index → ℝ) :
    0 ≤ node_n0005_realizedVariance observations returns := by
  unfold node_n0005_realizedVariance
  apply Finset.sum_nonneg
  intro i hi
  positivity

end PaperExtension

namespace PaperProgress

theorem realizedVariance_disjoint_union
    {Index : Type*} [DecidableEq Index]
    (first second : Finset Index) (returns : Index → ℝ)
    (hdisjoint : Disjoint first second) :
    PaperExtension.node_n0005_realizedVariance (first ∪ second) returns =
      PaperExtension.node_n0005_realizedVariance first returns +
        PaperExtension.node_n0005_realizedVariance second returns := by
  simp [PaperExtension.node_n0005_realizedVariance,
    Finset.sum_union hdisjoint]

end PaperProgress

namespace PaperProgress

noncomputable def sampledReturn
    (price : ℝ → ℝ) (intervalLength : ℝ) (subintervals period j : ℕ) : ℝ :=
  price (((period - 1 : ℕ) : ℝ) * intervalLength +
    intervalLength * (j : ℝ) / (subintervals : ℝ)) -
  price (((period - 1 : ℕ) : ℝ) * intervalLength +
    intervalLength * (((j - 1 : ℕ) : ℝ) / (subintervals : ℝ)))

theorem source_realizedVariance_eq_sampledVariance
    (price : ℝ → ℝ) (intervalLength : ℝ) (subintervals period : ℕ) :
    Source_015.hf_n0005 price intervalLength subintervals period =
      PaperExtension.node_n0005_realizedVariance
        (Finset.Icc 1 subintervals)
        (sampledReturn price intervalLength subintervals period) := by
  rfl

theorem realizedVariance_parallelogram
    {Index : Type*} (observations : Finset Index)
    (first second : Index → ℝ) :
    PaperExtension.node_n0005_realizedVariance observations
      (fun i => first i + second i) +
    PaperExtension.node_n0005_realizedVariance observations
      (fun i => first i - second i) =
    2 * PaperExtension.node_n0005_realizedVariance observations first +
      2 * PaperExtension.node_n0005_realizedVariance observations second := by
  unfold PaperExtension.node_n0005_realizedVariance
  calc
    (∑ i ∈ observations, (first i + second i) ^ 2) +
        (∑ i ∈ observations, (first i - second i) ^ 2) =
      ∑ i ∈ observations,
        ((first i + second i) ^ 2 + (first i - second i) ^ 2) := by
          rw [Finset.sum_add_distrib]
    _ = ∑ i ∈ observations,
          (2 * (first i) ^ 2 + 2 * (second i) ^ 2) := by
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = 2 * (∑ i ∈ observations, first i ^ 2) +
          2 * (∑ i ∈ observations, second i ^ 2) := by
      rw [Finset.sum_add_distrib]
      simp [Finset.mul_sum]

end PaperProgress

namespace PaperProgress

theorem aggregateReturn_squared_le_realizedVariance
    {Index : Type*} (observations : Finset Index)
    (returns : Index → ℝ) :
    (∑ i ∈ observations, returns i) ^ 2 ≤
      (observations.card : ℝ) *
        PaperExtension.node_n0005_realizedVariance observations returns := by
  simpa [PaperExtension.node_n0005_realizedVariance] using
    (sq_sum_le_card_mul_sum_sq (s := observations) (f := returns))

end PaperProgress

namespace PaperProgress

theorem realizedVariance_eq_zero_iff
    {Index : Type*} (observations : Finset Index)
    (returns : Index → ℝ) :
    PaperExtension.node_n0005_realizedVariance observations returns = 0 ↔
      ∀ i ∈ observations, returns i = 0 := by
  unfold PaperExtension.node_n0005_realizedVariance
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (returns i))]
  simp

end PaperProgress

namespace PaperProgress

theorem realizedVariance_signal_noise_decomposition
    {Index : Type*} (observations : Finset Index)
    (signal noise : Index → ℝ) :
    PaperExtension.node_n0005_realizedVariance observations
      (fun i => signal i + noise i) =
      PaperExtension.node_n0005_realizedVariance observations signal +
        2 * (∑ i ∈ observations, signal i * noise i) +
        PaperExtension.node_n0005_realizedVariance observations noise := by
  unfold PaperExtension.node_n0005_realizedVariance
  calc
    (∑ i ∈ observations, (signal i + noise i) ^ 2) =
      ∑ i ∈ observations,
        (signal i ^ 2 + 2 * (signal i * noise i) + noise i ^ 2) := by
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = (∑ i ∈ observations, signal i ^ 2) +
        2 * (∑ i ∈ observations, signal i * noise i) +
        (∑ i ∈ observations, noise i ^ 2) := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum]

end PaperProgress

namespace PaperProgress

theorem expected_realizedVariance_with_zeroMean_noise
    {Index Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P]
    (observations : Finset Index)
    (signal : Index → ℝ) (noise : Index → Ω → ℝ)
    (hnoise : ∀ i ∈ observations, MeasureTheory.Integrable (noise i) P)
    (hnoiseSquare : ∀ i ∈ observations,
      MeasureTheory.Integrable (fun ω => (noise i ω) ^ 2) P)
    (hzero : ∀ i ∈ observations, ∫ ω, noise i ω ∂P = 0) :
    (∫ ω, PaperExtension.node_n0005_realizedVariance observations
      (fun i => signal i + noise i ω) ∂P) =
      PaperExtension.node_n0005_realizedVariance observations signal +
        ∑ i ∈ observations, ∫ ω, (noise i ω) ^ 2 ∂P := by
  have hcross : MeasureTheory.Integrable
      (fun ω => ∑ i ∈ observations, signal i * noise i ω) P :=
    MeasureTheory.integrable_finsetSum observations
      (fun i hi => (hnoise i hi).const_mul (signal i))
  have hsquares : MeasureTheory.Integrable
      (fun ω => PaperExtension.node_n0005_realizedVariance observations
        (fun i => noise i ω)) P := by
    unfold PaperExtension.node_n0005_realizedVariance
    exact MeasureTheory.integrable_finsetSum observations hnoiseSquare
  have hpointwise (ω : Ω) :
      PaperExtension.node_n0005_realizedVariance observations
        (fun i => signal i + noise i ω) =
      PaperExtension.node_n0005_realizedVariance observations signal +
        2 * (∑ i ∈ observations, signal i * noise i ω) +
        PaperExtension.node_n0005_realizedVariance observations
          (fun i => noise i ω) :=
    realizedVariance_signal_noise_decomposition observations signal
      (fun i => noise i ω)
  have hfunction :
      (fun ω : Ω => PaperExtension.node_n0005_realizedVariance
        observations (fun i => signal i + noise i ω)) =
      (fun _ω : Ω =>
        PaperExtension.node_n0005_realizedVariance observations signal) +
      (fun ω : Ω => 2 * (∑ i ∈ observations, signal i * noise i ω)) +
      (fun ω : Ω => PaperExtension.node_n0005_realizedVariance
        observations (fun i => noise i ω)) := by
    funext ω
    exact hpointwise ω
  rw [hfunction]
  have hbaseline : MeasureTheory.Integrable
      (fun _ω : Ω => PaperExtension.node_n0005_realizedVariance
        observations signal) P := MeasureTheory.integrable_const _
  have hscaled : MeasureTheory.Integrable
      (fun ω : Ω => 2 * (∑ i ∈ observations, signal i * noise i ω)) P :=
    hcross.const_mul 2
  rw [MeasureTheory.integral_add' (hbaseline.add hscaled) hsquares,
    MeasureTheory.integral_add' hbaseline hscaled]
  simp only [MeasureTheory.integral_const, MeasureTheory.integral_const_mul]
  have hcrossIntegral :
      (∫ ω, ∑ i ∈ observations, signal i * noise i ω ∂P) = 0 := by
    rw [MeasureTheory.integral_finsetSum observations
      (fun i hi => (hnoise i hi).const_mul (signal i))]
    simp only [MeasureTheory.integral_const_mul]
    apply Finset.sum_eq_zero
    intro i hi
    rw [hzero i hi]
    ring
  rw [hcrossIntegral]
  simp only [mul_zero, add_zero]
  unfold PaperExtension.node_n0005_realizedVariance
  rw [MeasureTheory.integral_finsetSum observations hnoiseSquare]
  simp [MeasureTheory.Measure.real]

end PaperProgress

namespace PaperProgress

theorem expected_realizedVariance_ge_signal_with_zeroMean_noise
    {Index Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P]
    (observations : Finset Index)
    (signal : Index → ℝ) (noise : Index → Ω → ℝ)
    (hnoise : ∀ i ∈ observations, MeasureTheory.Integrable (noise i) P)
    (hnoiseSquare : ∀ i ∈ observations,
      MeasureTheory.Integrable (fun ω => (noise i ω) ^ 2) P)
    (hzero : ∀ i ∈ observations, ∫ ω, noise i ω ∂P = 0) :
    PaperExtension.node_n0005_realizedVariance observations signal ≤
      ∫ ω, PaperExtension.node_n0005_realizedVariance observations
        (fun i => signal i + noise i ω) ∂P := by
  rw [expected_realizedVariance_with_zeroMean_noise P observations
    signal noise hnoise hnoiseSquare hzero]
  have hnonnegative :
      0 ≤ ∑ i ∈ observations, ∫ ω, (noise i ω) ^ 2 ∂P := by
    apply Finset.sum_nonneg
    intro i hi
    exact MeasureTheory.integral_nonneg (fun ω => sq_nonneg (noise i ω))
  linarith

end PaperProgress

namespace PaperProgress

theorem sampledReturn_affine_price
    (slope intercept intervalLength : ℝ)
    (subintervals period j : ℕ)
    (hsubintervals : 0 < subintervals)
    (hj : 1 ≤ j) :
    sampledReturn (fun t => slope * t + intercept)
      intervalLength subintervals period j =
      slope * intervalLength / (subintervals : ℝ) := by
  unfold sampledReturn
  rw [Nat.cast_sub hj]
  have hnonzero : (subintervals : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hsubintervals)
  field_simp
  ring

theorem realizedVariance_affine_price
    (slope intercept intervalLength : ℝ)
    (subintervals period : ℕ)
    (hsubintervals : 0 < subintervals) :
    Source_015.hf_n0005
      (fun t => slope * t + intercept)
      intervalLength subintervals period =
    ((Finset.Icc 1 subintervals).card : ℝ) *
      (slope * intervalLength / (subintervals : ℝ)) ^ 2 := by
  rw [source_realizedVariance_eq_sampledVariance]
  unfold PaperExtension.node_n0005_realizedVariance
  have hconstant :
      (∑ j ∈ Finset.Icc 1 subintervals,
        (sampledReturn (fun t => slope * t + intercept)
          intervalLength subintervals period j) ^ 2) =
      ∑ _j ∈ Finset.Icc 1 subintervals,
        (slope * intervalLength / (subintervals : ℝ)) ^ 2 := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [sampledReturn_affine_price slope intercept intervalLength
      subintervals period j hsubintervals (Finset.mem_Icc.mp hj).1]
  rw [hconstant]
  simp

end PaperProgress

namespace PaperProgress

theorem realizedVariance_affine_price_inverse_sampling_rate
    (slope intercept intervalLength : ℝ)
    (subintervals period : ℕ)
    (hsubintervals : 0 < subintervals) :
    Source_015.hf_n0005
      (fun t => slope * t + intercept)
      intervalLength subintervals period =
    slope ^ 2 * intervalLength ^ 2 / (subintervals : ℝ) := by
  rw [realizedVariance_affine_price
    slope intercept intervalLength subintervals period hsubintervals]
  have hcard : (Finset.Icc 1 subintervals).card = subintervals := by
    simp
  rw [hcard]
  have hnonzero : (subintervals : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hsubintervals)
  field_simp

end PaperProgress



namespace PaperProgress

theorem realizedVariance_affine_price_independent_of_intercept_and_period
    (slope firstIntercept secondIntercept intervalLength : ℝ)
    (subintervals firstPeriod secondPeriod : ℕ)
    (hsubintervals : 0 < subintervals) :
    Source_015.hf_n0005
      (fun t => slope * t + firstIntercept)
      intervalLength subintervals firstPeriod =
    Source_015.hf_n0005
      (fun t => slope * t + secondIntercept)
      intervalLength subintervals secondPeriod := by
  rw [realizedVariance_affine_price_inverse_sampling_rate
    slope firstIntercept intervalLength subintervals firstPeriod
    hsubintervals]
  rw [realizedVariance_affine_price_inverse_sampling_rate
    slope secondIntercept intervalLength subintervals secondPeriod
    hsubintervals]

end PaperProgress
