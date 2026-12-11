import Mathlib

namespace Source_014

noncomputable def hf_n0001
    (Θ Ω : Type*) [MeasurableSpace Θ] [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (a : Set Θ → ℝ)
    (P : Ω → MeasureTheory.Measure Θ)
    (dirichletLaw : (k : ℕ) → (Fin k → ℝ) → MeasureTheory.Measure (Fin k → ℝ)) : Prop := (
  (a ∅ = 0) ∧
      (∀ B, MeasurableSet B → 0 ≤ a B) ∧
      (0 < a Set.univ) ∧
      (∀ B C, MeasurableSet B → MeasurableSet C → Disjoint B C →
        a (B ∪ C) = a B + a C) ∧
      (∀ ω, MeasureTheory.IsProbabilityMeasure (P ω)) ∧
      (∀ B, MeasurableSet B → Measurable (fun ω => P ω B)) ∧
      (∀ (k : ℕ), 0 < k → ∀ (B : Fin k → Set Θ),
        (∀ i, MeasurableSet (B i)) →
        (∀ i j, i ≠ j → Disjoint (B i) (B j)) →
        (⋃ i, B i) = Set.univ →
        MeasureTheory.Measure.map (fun ω i => (P ω (B i)).toReal) μ =
          dirichletLaw k (fun i => a (B i))) ∧
      (∀ B, MeasurableSet B → a B = 0 →
        ∀ᵐ ω ∂μ, P ω B = 0)
)

end Source_014

namespace Source_015

def hf_n0002 {U E : Type*} [MeasurableSpace U] [MeasurableSpace E] : (U → MeasureTheory.Measure E) → Prop := (
  fun κ => (∀ u, κ u Set.univ ≠ 0 ∧ κ u Set.univ ≠ ⊤) ∧ ∀ A : Set E, MeasurableSet A → Measurable (fun u => κ u A)
)

end Source_015

namespace Source_016

def hf_n0003 {Θ Ω : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (a : Set Θ → ℝ)
    (P : Ω → MeasureTheory.Measure Θ)
    (dirichletLaw : (k : ℕ) → (Fin k → ℝ) → MeasureTheory.Measure (Fin k → ℝ)) : Prop := (
  ∀ (k : ℕ), 0 < k → ∀ (B : Fin k → Set Θ),
        (∀ i, MeasurableSet (B i)) →
        (∀ i j, i ≠ j → Disjoint (B i) (B j)) →
        (⋃ i, B i) = Set.univ →
        MeasureTheory.Measure.map (fun ω i => (P ω (B i)).toReal) μ =
          dirichletLaw k (fun i => a (B i))
)

end Source_016

namespace PaperExtension

def node_n0002_isTransitionMeasure
    {Parameter Outcome : Type*}
    [MeasurableSpace Parameter] [MeasurableSpace Outcome]
    (kernel : Parameter → MeasureTheory.Measure Outcome) : Prop :=
  (∀ parameter,
      kernel parameter Set.univ < (⊤ : ENNReal) ∧
      kernel parameter Set.univ ≠ 0) ∧
    ∀ outcomeSet, MeasurableSet outcomeSet →
      Measurable fun parameter => kernel parameter outcomeSet

end PaperExtension

namespace PaperProgress

theorem constantTransitionMeasure
    {Parameter Outcome : Type*}
    [MeasurableSpace Parameter] [MeasurableSpace Outcome]
    (measure : MeasureTheory.Measure Outcome)
    (hfinite : measure Set.univ < (⊤ : ENNReal))
    (hnonzero : measure Set.univ ≠ 0) :
    PaperExtension.node_n0002_isTransitionMeasure
      (fun _ : Parameter => measure) := by
  constructor
  · intro parameter
    exact ⟨hfinite, hnonzero⟩
  · intro outcomeSet hmeasurable
    exact measurable_const

end PaperProgress

namespace PaperProgress

theorem sourceTransitionMeasure_iff_extension
    {Parameter Outcome : Type*}
    [MeasurableSpace Parameter] [MeasurableSpace Outcome]
    (kernel : Parameter → MeasureTheory.Measure Outcome) :
    Source_015.hf_n0002 kernel ↔
      PaperExtension.node_n0002_isTransitionMeasure kernel := by
  constructor
  · rintro ⟨hsize, hmeasurable⟩
    constructor
    · intro parameter
      rcases hsize parameter with ⟨hnonzero, hnotTop⟩
      exact ⟨lt_top_iff_ne_top.mpr hnotTop, hnonzero⟩
    · exact hmeasurable
  · rintro ⟨hsize, hmeasurable⟩
    constructor
    · intro parameter
      rcases hsize parameter with ⟨hfinite, hnonzero⟩
      exact ⟨hnonzero, lt_top_iff_ne_top.mp hfinite⟩
    · exact hmeasurable

end PaperProgress

namespace PaperProgress

theorem dirichletBaseMeasure_le_total
    (Θ Ω : Type*) [MeasurableSpace Θ] [MeasurableSpace Ω]
    (prior : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure prior]
    (baseMass : Set Θ → ℝ)
    (randomMeasure : Ω → MeasureTheory.Measure Θ)
    (dirichletLaw : (k : ℕ) → (Fin k → ℝ) →
      MeasureTheory.Measure (Fin k → ℝ))
    (hprocess : Source_014.hf_n0001 Θ Ω prior
      baseMass randomMeasure dirichletLaw)
    (event : Set Θ) (hmeasurable : MeasurableSet event) :
    baseMass event ≤ baseMass Set.univ := by
  rcases hprocess with ⟨_, hnonnegative, _, hadd, _, _, _, _⟩
  have hsum := hadd event eventᶜ hmeasurable hmeasurable.compl
    (disjoint_compl_right)
  rw [Set.union_compl_self] at hsum
  have hother := hnonnegative eventᶜ hmeasurable.compl
  linarith

end PaperProgress

namespace PaperProgress

theorem dirichletBaseMeasure_monotone
    (Θ Ω : Type*) [MeasurableSpace Θ] [MeasurableSpace Ω]
    (prior : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure prior]
    (baseMass : Set Θ → ℝ)
    (randomMeasure : Ω → MeasureTheory.Measure Θ)
    (dirichletLaw : (k : ℕ) → (Fin k → ℝ) →
      MeasureTheory.Measure (Fin k → ℝ))
    (hprocess : Source_014.hf_n0001 Θ Ω prior
      baseMass randomMeasure dirichletLaw)
    (first second : Set Θ)
    (hfirst : MeasurableSet first) (hsecond : MeasurableSet second)
    (hsubset : first ⊆ second) :
    baseMass first ≤ baseMass second := by
  rcases hprocess with ⟨_, hnonnegative, _, hadd, _, _, _, _⟩
  have hdiff : MeasurableSet (second \ first) := hsecond.diff hfirst
  have hdisjoint : Disjoint first (second \ first) := by
    rw [Set.disjoint_left]
    intro x hx hy
    exact hy.2 hx
  have hunion : first ∪ (second \ first) = second := by
    ext x
    constructor
    · intro hx
      rcases hx with hx | hx
      · exact hsubset hx
      · exact hx.1
    · intro hx
      by_cases ha : x ∈ first
      · exact Or.inl ha
      · exact Or.inr ⟨hx, ha⟩
  have hsum := hadd first (second \ first) hfirst hdiff hdisjoint
  rw [hunion] at hsum
  have hnonneg := hnonnegative (second \ first) hdiff
  linarith

end PaperProgress

namespace PaperProgress

noncomputable def finiteDirichletKernel
    (k : ℕ) (baseMass simplex : Fin k → ℝ) : ℝ :=
  ∏ i : Fin k, (simplex i) ^ (baseMass i - 1)

def finiteSampleLikelihood
    (k : ℕ) (counts : Fin k → ℕ) (simplex : Fin k → ℝ) : ℝ :=
  ∏ i : Fin k, (simplex i) ^ (counts i)

theorem finiteDirichletKernel_sample_update
    (k : ℕ) (baseMass simplex : Fin k → ℝ)
    (counts : Fin k → ℕ)
    (hpositive : ∀ i, 0 < simplex i) :
    finiteDirichletKernel k baseMass simplex *
      finiteSampleLikelihood k counts simplex =
      finiteDirichletKernel k
        (fun i => baseMass i + (counts i : ℝ)) simplex := by
  unfold finiteDirichletKernel finiteSampleLikelihood
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  have hexponent : baseMass i + (counts i : ℝ) - 1 =
      (baseMass i - 1) + (counts i : ℝ) := by ring
  rw [hexponent, Real.rpow_add (hpositive i), Real.rpow_natCast]

end PaperProgress

namespace PaperProgress

theorem finiteDirichletKernel_pos
    (k : ℕ) (baseMass simplex : Fin k → ℝ)
    (hpositive : ∀ i, 0 < simplex i) :
    0 < finiteDirichletKernel k baseMass simplex := by
  unfold finiteDirichletKernel
  apply Finset.prod_pos
  intro i hi
  exact Real.rpow_pos_of_pos (hpositive i) _

theorem finiteSampleLikelihood_pos
    (k : ℕ) (counts : Fin k → ℕ) (simplex : Fin k → ℝ)
    (hpositive : ∀ i, 0 < simplex i) :
    0 < finiteSampleLikelihood k counts simplex := by
  unfold finiteSampleLikelihood
  apply Finset.prod_pos
  intro i hi
  exact pow_pos (hpositive i) _

theorem finiteDirichletPosteriorKernel_pos
    (k : ℕ) (baseMass simplex : Fin k → ℝ)
    (counts : Fin k → ℕ)
    (hpositive : ∀ i, 0 < simplex i) :
    0 < finiteDirichletKernel k baseMass simplex *
      finiteSampleLikelihood k counts simplex := by
  exact mul_pos (finiteDirichletKernel_pos k baseMass simplex hpositive)
    (finiteSampleLikelihood_pos k counts simplex hpositive)

end PaperProgress

namespace PaperProgress

theorem finiteSampleLikelihood_add_counts
    (k : ℕ) (first second : Fin k → ℕ)
    (simplex : Fin k → ℝ) :
    finiteSampleLikelihood k (fun i => first i + second i) simplex =
      finiteSampleLikelihood k first simplex *
        finiteSampleLikelihood k second simplex := by
  unfold finiteSampleLikelihood
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  exact pow_add (simplex i) (first i) (second i)

theorem finiteDirichletKernel_sequential_sample_update
    (k : ℕ) (baseMass simplex : Fin k → ℝ)
    (first second : Fin k → ℕ)
    (hpositive : ∀ i, 0 < simplex i) :
    (finiteDirichletKernel k baseMass simplex *
      finiteSampleLikelihood k first simplex) *
      finiteSampleLikelihood k second simplex =
    finiteDirichletKernel k
      (fun i => baseMass i + (first i : ℝ) + (second i : ℝ)) simplex := by
  calc
    (finiteDirichletKernel k baseMass simplex *
        finiteSampleLikelihood k first simplex) *
        finiteSampleLikelihood k second simplex =
      finiteDirichletKernel k
        (fun i => baseMass i + (first i : ℝ)) simplex *
        finiteSampleLikelihood k second simplex := by
          rw [finiteDirichletKernel_sample_update k baseMass simplex first hpositive]
    _ = finiteDirichletKernel k
        (fun i => (baseMass i + (first i : ℝ)) + (second i : ℝ)) simplex :=
          finiteDirichletKernel_sample_update k
            (fun i => baseMass i + (first i : ℝ)) simplex second hpositive
    _ = finiteDirichletKernel k
        (fun i => baseMass i + (first i : ℝ) + (second i : ℝ)) simplex := rfl

end PaperProgress
