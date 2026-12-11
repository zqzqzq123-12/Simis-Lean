import Mathlib

namespace Source_021

def hf_n0045 (X : Type) (HolomorphicTwoForm : Type) (Closed : HolomorphicTwoForm → Prop) (Holomorphic : HolomorphicTwoForm → Prop) (NondegenerateAt : HolomorphicTwoForm → X → Prop) : Type := (
  {ω : HolomorphicTwoForm // Closed ω ∧ Holomorphic ω ∧ ∀ x : X, NondegenerateAt ω x}
)

end Source_021

namespace PaperExtension

def node_n0045_complexSymplectic
    {Form : Type*}
    (closed holomorphic nondegenerate : Form → Prop)
    (twoForm : Form) : Prop :=
  closed twoForm ∧ holomorphic twoForm ∧ nondegenerate twoForm

end PaperExtension

namespace PaperProgress

theorem globalSymplecticForm_has_localConditions
    {X Form : Type}
    (Closed Holomorphic : Form → Prop)
    (NondegenerateAt : Form → X → Prop)
    (ω : Source_021.hf_n0045 X Form Closed Holomorphic NondegenerateAt) :
    PaperExtension.node_n0045_complexSymplectic
      Closed Holomorphic (fun form => ∀ x, NondegenerateAt form x) ω.1 := by
  rcases ω with ⟨form, hclosed, hholomorphic, hnondegenerate⟩
  exact ⟨hclosed, hholomorphic, hnondegenerate⟩

end PaperProgress

namespace PaperProgress

theorem localConditions_give_globalSymplecticForm
    {X Form : Type}
    (Closed Holomorphic : Form → Prop)
    (NondegenerateAt : Form → X → Prop)
    (form : Form)
    (hlocal : PaperExtension.node_n0045_complexSymplectic
      Closed Holomorphic (fun ω => ∀ x, NondegenerateAt ω x) form) :
    ∃ ω : Source_021.hf_n0045 X Form Closed Holomorphic NondegenerateAt,
      ω.1 = form := by
  exact ⟨⟨form, hlocal.1, hlocal.2.1, hlocal.2.2⟩, rfl⟩

end PaperProgress

namespace PaperProgress

abbrev ComplexTwoForm (V : Type*) [AddCommGroup V] [Module ℂ V] :=
  V →ₗ[ℂ] V →ₗ[ℂ] ℂ

def AlgebraicNondegenerate {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ω : ComplexTwoForm V) : Prop :=
  ∀ v, (∀ w, ω v w = 0) → v = 0

def AlgebraicSymplectic {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ω : ComplexTwoForm V) : Prop :=
  (∀ v, ω v v = 0) ∧ AlgebraicNondegenerate ω

theorem algebraicSymplectic_smul
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ω : ComplexTwoForm V) (c : ℂ) (hc : c ≠ 0)
    (hω : AlgebraicSymplectic ω) :
    AlgebraicSymplectic (c • ω) := by
  constructor
  · intro v
    simpa [AlgebraicSymplectic] using congrArg (c * ·) (hω.1 v)
  · intro v hv
    apply hω.2 v
    intro w
    have h := hv w
    change c * ω v w = 0 at h
    exact (mul_eq_zero.mp h).resolve_left hc

end PaperProgress

namespace PaperProgress

theorem algebraicSymplectic_left_injective
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ω : ComplexTwoForm V)
    (hω : AlgebraicSymplectic ω) :
    Function.Injective ω := by
  intro first second heq
  have hradical : ω (first - second) = 0 := by
    rw [map_sub, heq, sub_self]
  have hzero : first - second = 0 := hω.2 (first - second)
    (fun vector => by rw [hradical]; rfl)
  exact sub_eq_zero.mp hzero

end PaperProgress
