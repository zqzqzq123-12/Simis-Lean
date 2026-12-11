import Mathlib

namespace Source_001

theorem hf_n0017
    (Surface : Type)
    (Track : Type)
    (largeRecurrent : Track → Prop)
    (carriedBy : Track → Track → Prop)
    (diagonalExtension : Track → Track → Prop)
    (Branch : Track → Type)
    (DifferenceBranch : Track → Track → Type)
    (boundedDegree : Surface → Nat)
    (traversedDegree : (σ : Track) → (τ' τ : Track) → DifferenceBranch τ' τ → Nat)
    (uniformDegreeBound : ∀ (S : Surface) (σ τ σ' τ' : Track),
      carriedBy σ τ → largeRecurrent σ → diagonalExtension σ σ' →
      diagonalExtension τ τ' → carriedBy σ' τ' →
      ∀ b : DifferenceBranch τ' τ,
        traversedDegree σ' τ' τ b ≤ boundedDegree S)
    (S : Surface)
    (σ τ σ' τ' : Track)
    (hστ : carriedBy σ τ)
    (hlarge : largeRecurrent σ)
    (hσ' : diagonalExtension σ σ')
    (hτ' : diagonalExtension τ τ')
    (hcarried : carriedBy σ' τ') :
    ∀ b : DifferenceBranch τ' τ,
      ∃ m0 : Nat, m0 = boundedDegree S ∧
        traversedDegree σ' τ' τ b ≤ m0 := by
  intro b
  refine ⟨boundedDegree S, rfl, ?_⟩
  exact uniformDegreeBound S σ τ σ' τ' hστ hlarge hσ' hτ' hcarried b

end Source_001

namespace Source_015

def hf_n0059 (X : Type*) [MetricSpace X] : Prop :=
  let Interval := Set.Icc (0 : ℝ) 1
  let IsSegment := fun (x y : X) (path : Interval → X) =>
    path ⟨0, by simp [Interval]⟩ = x ∧
      path ⟨1, by simp [Interval]⟩ = y ∧
      ∀ s t : Interval,
        dist (path s) (path t) =
          |(s : ℝ) - (t : ℝ)| * dist x y
  (∀ x y : X, ∃ path : Interval → X, IsSegment x y path) ∧
    ∃ δ : ℝ, 0 ≤ δ ∧
      ∀ x y z : X, ∀ γxz γxy γyz : Interval → X,
        IsSegment x z γxz →
        IsSegment x y γxy →
        IsSegment y z γyz →
        ∀ p : Interval, ∃ q : Interval,
          min (dist (γxz p) (γxy q))
            (dist (γxz p) (γyz q)) ≤ δ

end Source_015

namespace Source_016

def hf_n0062 {X : Type} [PseudoMetricSpace X] {I : Set ℝ} (hI : Set.OrdConnected I) (γ : I → X) : Prop :=
  ∃ (π : X → I) (a b c : ℝ), 0 < a ∧ 0 < b ∧ 0 < c ∧ (∀ t : I, Metric.diam (γ '' {u : I | min (t : ℝ) (π (γ t) : ℝ) ≤ (u : ℝ) ∧ (u : ℝ) ≤ max (t : ℝ) (π (γ t) : ℝ)}) ≤ c) ∧ (∀ x y : X, dist x y ≤ 1 → Metric.diam (γ '' {u : I | min (π x : ℝ) (π y : ℝ) ≤ (u : ℝ) ∧ (u : ℝ) ≤ max (π x : ℝ) (π y : ℝ)}) ≤ c) ∧ (∀ x y : X, dist x (γ (π x)) ≥ a → dist x y ≤ b * dist x (γ (π x)) → Metric.diam (γ '' {u : I | min (π x : ℝ) (π y : ℝ) ≤ (u : ℝ) ∧ (u : ℝ) ≤ max (π x : ℝ) (π y : ℝ)}) ≤ c)

end Source_016

namespace Source_017

def hf_n0071 : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ 0 < p.2 ∧ p.1 < min (1 / 2) (p.2 ^ 2)}

end Source_017

namespace Source_029

def hf_n0060 (Curve : Type) (IsSimple : Curve → Prop) (IsNontrivial : Curve → Prop) (IsNonPeripheral : Curve → Prop) (DisjointlyRealizable : Finset Curve → Prop) : ℕ → Type := (
  fun k => {s : Finset Curve // s.card = k + 1 ∧ (∀ γ ∈ s, IsSimple γ ∧ IsNontrivial γ ∧ IsNonPeripheral γ) ∧ DisjointlyRealizable s}
)

end Source_029

namespace PaperExtension

noncomputable def node_n0117_distanceToTrack
    {Curve : Type*} (distance : Curve → Curve → ℝ)
    (vertices : Set Curve) (curve : Curve) : ℝ :=
  sInf { radius | ∃ vertex ∈ vertices, radius = distance curve vertex }

end PaperExtension

namespace PaperProgress

theorem trainTrack_parameters_small
    (a b : ℝ) (h : (a, b) ∈ Source_017.hf_n0071) :
    0 < a ∧ a < (1 / 2 : ℝ) ∧ 0 < b := by
  rcases h with ⟨ha, hb, hab⟩
  exact ⟨ha, lt_of_lt_of_le hab (min_le_left _ _), hb⟩

end PaperProgress

namespace PaperProgress

theorem distanceToTrack_nonneg
    {Curve : Type*} (distance : Curve → Curve → ℝ)
    (hdistance : ∀ first second, 0 ≤ distance first second)
    (vertices : Set Curve) (curve : Curve) :
    0 ≤ PaperExtension.node_n0117_distanceToTrack
      distance vertices curve := by
  unfold PaperExtension.node_n0117_distanceToTrack
  apply Real.sInf_nonneg
  intro radius hradius
  obtain ⟨vertex, hvertex, rfl⟩ := hradius
  exact hdistance curve vertex

end PaperProgress


namespace PaperProgress

theorem distanceToTrack_le_vertex
    {Curve : Type*} (distance : Curve → Curve → ℝ)
    (hdistance : ∀ first second, 0 ≤ distance first second)
    (vertices : Set Curve) (curve vertex : Curve)
    (hvertex : vertex ∈ vertices) :
    PaperExtension.node_n0117_distanceToTrack
      distance vertices curve ≤ distance curve vertex := by
  unfold PaperExtension.node_n0117_distanceToTrack
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro radius ⟨other, hother, rfl⟩
    exact hdistance curve other
  · exact ⟨vertex, hvertex, rfl⟩

theorem distanceToTrack_zero_of_self
    {Curve : Type*} (distance : Curve → Curve → ℝ)
    (hdistance : ∀ first second, 0 ≤ distance first second)
    (hself : ∀ vertex, distance vertex vertex = 0)
    (vertices : Set Curve) (curve : Curve)
    (hcurve : curve ∈ vertices) :
    PaperExtension.node_n0117_distanceToTrack
      distance vertices curve = 0 := by
  apply le_antisymm
  · simpa [hself curve] using
      distanceToTrack_le_vertex distance hdistance vertices
        curve curve hcurve
  · exact distanceToTrack_nonneg distance hdistance vertices curve

end PaperProgress
