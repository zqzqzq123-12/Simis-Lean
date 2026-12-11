import Mathlib

namespace Source_013

noncomputable def hf_n0001 (b : ℝ → ℝ) (c : ℝ → ℝ) (θ : ℝ) (y : ℝ) : ℝ := (
  Real.exp (y * θ - b θ + c y)
)

end Source_013

namespace Source_014

def hf_n0002 {p : ℕ} (β : Fin (p + 1) → ℝ) (μ : ℝ → ℝ) (b' : ℝ → ℝ) (θ : ℝ → ℝ) (gInv : ℝ → ℝ) : Prop := (
  ∀ x : ℝ, μ x = b' (θ x) ∧ b' (θ x) = gInv (∑ j : Fin (p + 1), β j * x ^ (j : ℕ))
)

end Source_014

namespace Source_015

noncomputable def hf_n0003 (p : ℕ) (β : Fin p → ℝ) (γ : ℝ) : Finset (Fin p) := (
  {j | γ ≤ |β j|}
)

end Source_015

namespace PaperExtension

def node_n0003_screenedVariables
    {Variables : ℕ} (coefficient : Fin Variables → ℝ)
    (threshold : ℝ) : Set (Fin Variables) :=
  { coordinate | threshold ≤ |coefficient coordinate| }

end PaperExtension

namespace PaperProgress

theorem screenedVariables_antitone
    {p : ℕ} (coefficient : Fin p → ℝ)
    {lowerThreshold upperThreshold : ℝ}
    (hthreshold : lowerThreshold ≤ upperThreshold) :
    PaperExtension.node_n0003_screenedVariables coefficient upperThreshold ⊆
      PaperExtension.node_n0003_screenedVariables coefficient lowerThreshold := by
  intro coordinate hselected
  exact le_trans hthreshold hselected

end PaperProgress

namespace PaperProgress

theorem screenedVariables_eq_nonzero_support
    {p : ℕ} (coefficient : Fin p → ℝ)
    (threshold : ℝ) (hthreshold : 0 < threshold)
    (hbetaMin : ∀ coordinate,
      coefficient coordinate ≠ 0 → threshold ≤ |coefficient coordinate|) :
    PaperExtension.node_n0003_screenedVariables coefficient threshold =
      {coordinate | coefficient coordinate ≠ 0} := by
  ext coordinate
  constructor
  · intro hselected hzero
    change threshold ≤ |coefficient coordinate| at hselected
    rw [hzero] at hselected
    simp at hselected
    linarith
  · intro hnonzero
    exact hbetaMin coordinate hnonzero

end PaperProgress

namespace PaperProgress

theorem screenedVariables_cardinality_energy_bound
    {p : ℕ} (coefficient : Fin p → ℝ)
    (threshold : ℝ) (hthreshold : 0 < threshold) :
    ((Source_015.hf_n0003 p coefficient threshold).card : ℝ) * threshold ^ 2 ≤
      ∑ coordinate : Fin p, coefficient coordinate ^ 2 := by
  classical
  let selected := Source_015.hf_n0003 p coefficient threshold
  have hselected (coordinate : Fin p) (hmem : coordinate ∈ selected) :
      threshold ≤ |coefficient coordinate| := by
    simpa [selected, Source_015.hf_n0003] using hmem
  have hlocal : (selected.card : ℝ) * threshold ^ 2 ≤
      ∑ coordinate ∈ selected, coefficient coordinate ^ 2 := by
    calc
      (selected.card : ℝ) * threshold ^ 2 =
          ∑ coordinate ∈ selected, threshold ^ 2 := by simp
      _ ≤ ∑ coordinate ∈ selected, coefficient coordinate ^ 2 := by
        apply Finset.sum_le_sum
        intro coordinate hmem
        have hsquare := (sq_le_sq₀ (le_of_lt hthreshold)
          (abs_nonneg (coefficient coordinate))).mpr (hselected coordinate hmem)
        simpa only [sq_abs] using hsquare
  have hglobal : (∑ coordinate ∈ selected, coefficient coordinate ^ 2) ≤
      ∑ coordinate : Fin p, coefficient coordinate ^ 2 := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ selected)
    intro coordinate hmem hnot
    positivity
  exact hlocal.trans hglobal

theorem screenedVariables_cardinality_le_energy_div_threshold
    {p : ℕ} (coefficient : Fin p → ℝ)
    (threshold : ℝ) (hthreshold : 0 < threshold) :
    ((Source_015.hf_n0003 p coefficient threshold).card : ℝ) ≤
      (∑ coordinate : Fin p, coefficient coordinate ^ 2) / threshold ^ 2 := by
  exact (le_div_iff₀ (pow_pos hthreshold 2)).mpr
    (screenedVariables_cardinality_energy_bound coefficient threshold hthreshold)

end PaperProgress

namespace PaperProgress

theorem screenedVariables_contains_true_support
    {p : ℕ} (truth estimate : Fin p → ℝ)
    (threshold error : ℝ)
    (herror : ∀ coordinate, |estimate coordinate - truth coordinate| ≤ error)
    (hsignal : ∀ coordinate, truth coordinate ≠ 0 →
      threshold + error ≤ |truth coordinate|) :
    {coordinate | truth coordinate ≠ 0} ⊆
      PaperExtension.node_n0003_screenedVariables estimate threshold := by
  intro coordinate hnonzero
  have htriangle := abs_add_le
    (estimate coordinate) (truth coordinate - estimate coordinate)
  have hsum : estimate coordinate + (truth coordinate - estimate coordinate) =
      truth coordinate := by ring
  rw [hsum, abs_sub_comm] at htriangle
  change threshold ≤ |estimate coordinate|
  linarith [hsignal coordinate hnonzero, herror coordinate]

theorem screenedVariables_exact_support_of_uniform_error
    {p : ℕ} (truth estimate : Fin p → ℝ)
    (threshold error : ℝ)
    (herror : ∀ coordinate, |estimate coordinate - truth coordinate| ≤ error)
    (hthreshold : error < threshold)
    (hsignal : ∀ coordinate, truth coordinate ≠ 0 →
      threshold + error ≤ |truth coordinate|) :
    PaperExtension.node_n0003_screenedVariables estimate threshold =
      {coordinate | truth coordinate ≠ 0} := by
  apply Set.Subset.antisymm
  · intro coordinate hselected
    by_contra hzero
    have hselected' : threshold ≤ |estimate coordinate| := hselected
    have hzero' : truth coordinate = 0 := by simpa using hzero
    have herr : |estimate coordinate| ≤ error := by
      simpa [hzero'] using herror coordinate
    linarith
  · exact screenedVariables_contains_true_support
      truth estimate threshold error herror hsignal

end PaperProgress

namespace PaperProgress

theorem screenedVariables_exact_support_of_signal_gap
    {p : ℕ} (truth estimate : Fin p → ℝ)
    (signal error : ℝ)
    (herror : ∀ coordinate, |estimate coordinate - truth coordinate| ≤ error)
    (hsignal : ∀ coordinate, truth coordinate ≠ 0 →
      signal ≤ |truth coordinate|)
    (hgap : 2 * error < signal) :
    PaperExtension.node_n0003_screenedVariables estimate (signal / 2) =
      {coordinate | truth coordinate ≠ 0} := by
  apply screenedVariables_exact_support_of_uniform_error
    truth estimate (signal / 2) error herror
  · linarith
  · intro coordinate hnonzero
    have hminimum := hsignal coordinate hnonzero
    linarith

end PaperProgress

namespace PaperProgress

theorem screenedVariables_exact_support_with_high_probability
    {Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω)
    {p : ℕ} (truth : Fin p → ℝ) (estimate : Ω → Fin p → ℝ)
    (signal error : ℝ)
    (hsignal : ∀ coordinate, truth coordinate ≠ 0 →
      signal ≤ |truth coordinate|)
    (hgap : 2 * error < signal)
    (failureProbability : ENNReal)
    (hprobability : (1 : ENNReal) - failureProbability ≤
      P {ω | ∀ coordinate,
        |estimate ω coordinate - truth coordinate| ≤ error}) :
    (1 : ENNReal) - failureProbability ≤
      P {ω | PaperExtension.node_n0003_screenedVariables
        (estimate ω) (signal / 2) =
          {coordinate | truth coordinate ≠ 0}} := by
  calc
    (1 : ENNReal) - failureProbability ≤
        P {ω | ∀ coordinate,
          |estimate ω coordinate - truth coordinate| ≤ error} := hprobability
    _ ≤ P {ω | PaperExtension.node_n0003_screenedVariables
        (estimate ω) (signal / 2) =
          {coordinate | truth coordinate ≠ 0}} := by
      apply MeasureTheory.measure_mono
      intro ω hω
      exact screenedVariables_exact_support_of_signal_gap
        truth (estimate ω) signal error hω hsignal hgap

end PaperProgress

namespace PaperProgress

theorem screenedVariables_no_false_positives_of_uniform_error
    {p : ℕ} (truth estimate : Fin p → ℝ)
    (threshold error : ℝ)
    (herror : ∀ coordinate,
      |estimate coordinate - truth coordinate| ≤ error)
    (hthreshold : error < threshold) :
    Source_015.hf_n0003 p estimate threshold ⊆
      Finset.univ.filter (fun coordinate : Fin p => truth coordinate ≠ 0) := by
  intro coordinate hselected
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_contra hzero
  have hzero' : truth coordinate = 0 := by simpa using hzero
  have hselected' : threshold ≤ |estimate coordinate| := by
    simpa [Source_015.hf_n0003] using hselected
  have herr : |estimate coordinate| ≤ error := by
    simpa [hzero'] using herror coordinate
  linarith

end PaperProgress

namespace PaperProgress

theorem screenedVariables_no_false_positives_with_high_probability
    {Ω : Type*} [MeasurableSpace Ω]
    (probability : MeasureTheory.Measure Ω)
    {p : ℕ} (truth : Fin p → ℝ) (estimate : Ω → Fin p → ℝ)
    (threshold error : ℝ) (hthreshold : error < threshold)
    (failureProbability : ENNReal)
    (hprobability : (1 : ENNReal) - failureProbability ≤
      probability {ω | ∀ coordinate,
        |estimate ω coordinate - truth coordinate| ≤ error}) :
    (1 : ENNReal) - failureProbability ≤
      probability {ω | Source_015.hf_n0003 p (estimate ω) threshold ⊆
        Finset.univ.filter
          (fun coordinate : Fin p => truth coordinate ≠ 0)} := by
  calc
    (1 : ENNReal) - failureProbability ≤
        probability {ω | ∀ coordinate,
          |estimate ω coordinate - truth coordinate| ≤ error} := hprobability
    _ ≤ probability {ω | Source_015.hf_n0003 p (estimate ω) threshold ⊆
        Finset.univ.filter
          (fun coordinate : Fin p => truth coordinate ≠ 0)} := by
      apply MeasureTheory.measure_mono
      intro ω hω
      exact screenedVariables_no_false_positives_of_uniform_error
        truth (estimate ω) threshold error hω hthreshold

end PaperProgress
