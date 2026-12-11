import Mathlib

namespace Source_012

noncomputable def hf_n0109 (T : ℝ) (K : Type) [MeasurableSpace K] : Type :=
  {u : ℝ → K // Measurable u}

end Source_012

namespace Source_016

noncomputable def hf_n0007 {V : Type*} (S : ℕ → Set (V × ℝ)) : ℕ → ℝ := (
  fun n => sInf {a : ℝ | ∃ v : V, (v, a) ∈ S n}
)

end Source_016

namespace Source_017

def hf_n0008 (V : Type) (dist : V → V → ℝ) (α : ℝ) (S : Set (V × ℝ)) (vₙ : V) (aₙ mₙ : ℝ) : Set (V × ℝ) := (
  {p | p ∈ S ∧ (let (v, a) := p; (a - aₙ) + α * dist vₙ v ≤ 0)}
)

end Source_017

namespace Source_019

def hf_n0016 {𝕜 : Type*} [NontriviallyNormedField 𝕜] {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V] [CompleteSpace V] {W : Type*} [NormedAddCommGroup W] [NormedSpace 𝕜 W] [CompleteSpace W] (U : Set V) (F : V → W) : Prop := (
  ∀ x ∈ U, ∃ L : V →L[𝕜] W, HasFDerivAt F L x
)

end Source_019

namespace PaperExtension

def node_n0011_epigraph
    {Space : Type*} (functional : Space → ℝ) : Set (Space × ℝ) :=
  { pair | functional pair.1 ≤ pair.2 }

theorem node_n0011_mem_epigraph
    {Space : Type*} (functional : Space → ℝ)
    (point : Space) (value : ℝ) :
    (point, value) ∈ node_n0011_epigraph functional ↔
      functional point ≤ value := Iff.rfl

end PaperExtension

namespace PaperProgress

theorem epigraph_upward_closed
    {Space : Type*} (functional : Space → ℝ)
    (point : Space) {lower upper : ℝ}
    (hlower : (point, lower) ∈ PaperExtension.node_n0011_epigraph functional)
    (hupper : lower ≤ upper) :
    (point, upper) ∈ PaperExtension.node_n0011_epigraph functional := by
  change functional point ≤ upper
  exact hlower.trans hupper

end PaperProgress

namespace PaperProgress

theorem epigraph_convex
    {Space : Type*} [AddCommGroup Space] [Module ℝ Space]
    (functional : Space → ℝ)
    (hconvex : ConvexOn ℝ Set.univ functional) :
    Convex ℝ (PaperExtension.node_n0011_epigraph functional) := by
  simpa [PaperExtension.node_n0011_epigraph] using
    hconvex.convex_epigraph

end PaperProgress

namespace PaperProgress

theorem epigraph_max_eq_intersection
    {Space : Type*} (first second : Space → ℝ) :
    PaperExtension.node_n0011_epigraph
      (fun point => max (first point) (second point)) =
      PaperExtension.node_n0011_epigraph first ∩
        PaperExtension.node_n0011_epigraph second := by
  ext pair
  simp [PaperExtension.node_n0011_epigraph]

end PaperProgress

namespace PaperProgress

theorem epigraph_max_convex
    {Space : Type*} [AddCommGroup Space] [Module ℝ Space]
    (first second : Space → ℝ)
    (hfirst : ConvexOn ℝ Set.univ first)
    (hsecond : ConvexOn ℝ Set.univ second) :
    Convex ℝ (PaperExtension.node_n0011_epigraph
      (fun point => max (first point) (second point))) := by
  rw [epigraph_max_eq_intersection]
  exact (epigraph_convex first hfirst).inter
    (epigraph_convex second hsecond)

end PaperProgress

namespace PaperProgress

theorem epigraph_closed_iff_lowerSemicontinuous
    {Space : Type*} [TopologicalSpace Space]
    (functional : Space → ℝ) :
    IsClosed (PaperExtension.node_n0011_epigraph functional) ↔
      LowerSemicontinuous functional := by
  simpa [PaperExtension.node_n0011_epigraph] using
    (lowerSemicontinuous_iff_isClosed_epigraph (f := functional)).symm

end PaperProgress

namespace PaperProgress

theorem epigraph_pointwise_max_closed
    {Space : Type*} [TopologicalSpace Space]
    (first second : Space → ℝ)
    (hfirst : LowerSemicontinuous first)
    (hsecond : LowerSemicontinuous second) :
    IsClosed (PaperExtension.node_n0011_epigraph
      (fun point => max (first point) (second point))) := by
  rw [epigraph_max_eq_intersection]
  exact ((epigraph_closed_iff_lowerSemicontinuous first).2 hfirst).inter
    ((epigraph_closed_iff_lowerSemicontinuous second).2 hsecond)

theorem lowerSemicontinuous_pointwise_max_from_epigraph
    {Space : Type*} [TopologicalSpace Space]
    (first second : Space → ℝ)
    (hfirst : LowerSemicontinuous first)
    (hsecond : LowerSemicontinuous second) :
    LowerSemicontinuous (fun point => max (first point) (second point)) := by
  exact (epigraph_closed_iff_lowerSemicontinuous
    (fun point => max (first point) (second point))).1
    (epigraph_pointwise_max_closed first second hfirst hsecond)

end PaperProgress

namespace PaperProgress

def pointwiseListMax {Space : Type*}
    (base : Space → ℝ) : List (Space → ℝ) → Space → ℝ
  | [] => base
  | functional :: rest =>
      pointwiseListMax (fun point => max (base point) (functional point)) rest

theorem lowerSemicontinuous_pointwiseListMax
    {Space : Type*} [TopologicalSpace Space]
    (functions : List (Space → ℝ))
    (base : Space → ℝ)
    (hbase : LowerSemicontinuous base)
    (hfunctions : ∀ functional ∈ functions,
      LowerSemicontinuous functional) :
    LowerSemicontinuous (pointwiseListMax base functions) := by
  revert base hbase hfunctions
  induction functions with
  | nil =>
      intro base hbase _
      simpa [pointwiseListMax] using hbase
  | cons functional rest ih =>
      intro base hbase hfunctions
      have hfunctional : LowerSemicontinuous functional :=
        hfunctions functional (by simp)
      have hrest : ∀ other ∈ rest,
          LowerSemicontinuous other := by
        intro other hmem
        exact hfunctions other (by simp [hmem])
      change LowerSemicontinuous
        (pointwiseListMax
          (fun point => max (base point) (functional point)) rest)
      exact ih (fun point => max (base point) (functional point))
        (lowerSemicontinuous_pointwise_max_from_epigraph
          base functional hbase hfunctional) hrest

end PaperProgress


namespace PaperProgress

theorem epigraph_add_at_same_point
    {Space : Type*} (first second : Space → ℝ)
    (point : Space) (firstValue secondValue : ℝ)
    (hfirst : (point, firstValue) ∈
      PaperExtension.node_n0011_epigraph first)
    (hsecond : (point, secondValue) ∈
      PaperExtension.node_n0011_epigraph second) :
    (point, firstValue + secondValue) ∈
      PaperExtension.node_n0011_epigraph
        (fun x => first x + second x) := by
  change first point ≤ firstValue at hfirst
  change second point ≤ secondValue at hsecond
  exact add_le_add hfirst hsecond

theorem epigraph_positive_scale
    {Space : Type*} (functional : Space → ℝ)
    (scale : ℝ) (hscale : 0 < scale)
    (point : Space) (value : ℝ) :
    (point, value) ∈ PaperExtension.node_n0011_epigraph functional ↔
      (point, scale * value) ∈
        PaperExtension.node_n0011_epigraph
          (fun x => scale * functional x) := by
  change functional point ≤ value ↔
    scale * functional point ≤ scale * value
  constructor
  · intro h
    have hnonneg : 0 ≤ scale * (value - functional point) :=
      mul_nonneg (le_of_lt hscale) (sub_nonneg.mpr h)
    nlinarith
  · intro h
    by_contra hnot
    have hlt : 0 < functional point - value :=
      sub_pos.mpr (lt_of_not_ge hnot)
    have hpos := mul_pos hscale hlt
    nlinarith

end PaperProgress
