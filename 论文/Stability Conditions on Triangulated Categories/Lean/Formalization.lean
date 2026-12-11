import Mathlib

namespace Source_016

def hf_n0034 (D : Type) [Zero D] (A : Set D) (a b ε : ℝ) (ψ : D → ℝ) (E : D) (nonzero : E ≠ 0) (mem : E ∈ A) : Prop := (
  a + ε ≤ ψ E ∧ ψ E ≤ b - ε
)

end Source_016

namespace Source_017

def hf_n0039 (D : Type) (Hom : D → D → Type) (shift : D → D) (zero : D) (P : ℝ → Set D) (FullAdditive : ℝ → Prop) (Filtration : D → List ℝ → Prop) : Prop := (
  (∀ φ : ℝ, FullAdditive φ) ∧
    (∀ φ : ℝ, P (φ + 1) = Set.image shift (P φ)) ∧
    (∀ (φ₁ φ₂ : ℝ) (A₁ A₂ : D), φ₁ > φ₂ → A₁ ∈ P φ₁ → A₂ ∈ P φ₂ → ∀ f : Hom A₁ A₂, False) ∧
    (∀ E : D, E ≠ zero → ∃ phases : List ℝ,
      phases ≠ [] ∧ List.Pairwise (fun a b : ℝ => a > b) phases ∧ Filtration E phases)
)

end Source_017

namespace Source_018

def hf_n0041 (Obj : Type) (D : Obj → Prop) (isZero : Obj → Prop)
    (phaseMinus phasePlus : Obj → ℝ) (a b : ℝ) : Set Obj := (
  {E | D E ∧ (isZero E ∨ (¬ isZero E ∧ a < phaseMinus E ∧ phaseMinus E ≤ phasePlus E ∧ phasePlus E < b))}
)

end Source_018

namespace Source_019

noncomputable def hf_n0043
    {Stab : Type} (normσ : Stab → Stab → ENNReal) (d : Stab → Stab → ℝ)
    (σ : Stab) (ε : ℝ) (hε : 0 < ε ∧ ε < (1 / 4 : ℝ)) : Set Stab := (
  {τ | normσ τ σ < ENNReal.ofReal (Real.sin (Real.pi * ε)) ∧ d σ τ < ε}
)

end Source_019

namespace Source_020

def hf_n0044 {K Obj : Type} [AddCommGroup K] (classOf : Obj → K) (isZero : Obj → Prop) : (K →+ ℂ) → Prop := (
  fun Z => ∀ E, ¬ isZero E → ((Z (classOf E)).im > 0 ∨ (Z (classOf E)).im = 0 ∧ (Z (classOf E)).re < 0)
)

end Source_020

namespace Source_021

def hf_n0045 (Obj : Type) (zero : Obj) (Sub : Obj → Obj → Prop) (φ : Obj → ℝ) (E : Obj) : Prop := (
  E ≠ zero ∧ ∀ A : Obj, A ≠ zero → Sub A E → φ A ≤ φ E
)

end Source_021

namespace PaperExtension

def node_n0045_semistable
    {Object : Type*}
    (nonzero : Object → Prop)
    (subobject : Object → Object → Prop)
    (phase : Object → ℝ) (object : Object) : Prop :=
  nonzero object ∧
    ∀ sub, subobject sub object → phase sub ≤ phase object

end PaperExtension

namespace PaperProgress

theorem phaseInterval_ordered
    (D : Type) [Zero D] (A : Set D)
    (a b ε : ℝ) (ψ : D → ℝ) (E : D)
    (hnonzero : E ≠ 0) (hmem : E ∈ A)
    (hε : 0 ≤ ε)
    (hphase : Source_016.hf_n0034 D A a b ε ψ E hnonzero hmem) :
    a ≤ b := by
  rcases hphase with ⟨hlower, hupper⟩
  linarith

end PaperProgress

namespace PaperProgress

theorem centralCharge_nonzero_of_positive_cone
    {K Obj : Type} [AddCommGroup K]
    (classOf : Obj → K) (isZero : Obj → Prop)
    (centralCharge : K →+ ℂ)
    (hpositive : Source_020.hf_n0044 classOf isZero centralCharge)
    (object : Obj) (hnonzero : ¬ isZero object) :
    centralCharge (classOf object) ≠ 0 := by
  rcases hpositive object hnonzero with himag | ⟨himag, hreal⟩
  · intro hzero
    rw [hzero] at himag
    simp at himag
  · intro hzero
    rw [hzero] at hreal
    simp at hreal

end PaperProgress

namespace PaperProgress

def iteratedSliceShift {Object : Type*}
    (shift : Object → Object) : ℕ → Set Object → Set Object
  | 0, slice => slice
  | n + 1, slice => shift '' iteratedSliceShift shift n slice

theorem slicing_shift_by_natural
    (Object : Type) (Hom : Object → Object → Type)
    (shift : Object → Object) (zero : Object)
    (slicing : ℝ → Set Object) (FullAdditive : ℝ → Prop)
    (Filtration : Object → List ℝ → Prop)
    (hstab : Source_017.hf_n0039 Object Hom shift zero slicing FullAdditive Filtration)
    (n : ℕ) (phase : ℝ) :
    slicing (phase + n) = iteratedSliceShift shift n (slicing phase) := by
  induction n with
  | zero => simp [iteratedSliceShift]
  | succ n ih =>
      have harg : phase + (n + 1 : ℕ) = (phase + n) + 1 := by
        push_cast
        ring
      rw [harg, hstab.2.1 (phase + n), ih]
      rfl

end PaperProgress

namespace PaperProgress

theorem distinct_slices_disjoint
    (Object : Type) (Hom : Object → Object → Type)
    (identityMorphism : ∀ object, Hom object object)
    (shift : Object → Object) (zero : Object)
    (slicing : ℝ → Set Object) (FullAdditive : ℝ → Prop)
    (Filtration : Object → List ℝ → Prop)
    (hstab : Source_017.hf_n0039 Object Hom shift zero
      slicing FullAdditive Filtration)
    (firstPhase secondPhase : ℝ)
    (hdistinct : firstPhase ≠ secondPhase) :
    Disjoint (slicing firstPhase) (slicing secondPhase) := by
  rw [Set.disjoint_left]
  intro object hfirst hsecond
  rcases lt_trichotomy firstPhase secondPhase with hlt | heq | hgt
  · exact (hstab.2.2.1 secondPhase firstPhase object object
      hlt hsecond hfirst) (identityMorphism object)
  · exact (hdistinct heq).elim
  · exact (hstab.2.2.1 firstPhase secondPhase object object
      hgt hfirst hsecond) (identityMorphism object)

end PaperProgress

namespace PaperProgress

def IsPositiveCentralCharge (value : ℂ) : Prop :=
  0 < value.im ∨ (value.im = 0 ∧ value.re < 0)

theorem positiveCentralCharge_add
    (first second : ℂ)
    (hfirst : IsPositiveCentralCharge first)
    (hsecond : IsPositiveCentralCharge second) :
    IsPositiveCentralCharge (first + second) := by
  unfold IsPositiveCentralCharge at *
  rcases hfirst with hfirst | ⟨hfirst, hfirstReal⟩
  · rcases hsecond with hsecond | ⟨hsecond, hsecondReal⟩
    · left
      simpa only [Complex.add_im] using add_pos hfirst hsecond
    · left
      simpa only [Complex.add_im, hsecond, add_zero] using hfirst
  · rcases hsecond with hsecond | ⟨hsecond, hsecondReal⟩
    · left
      simpa only [Complex.add_im, hfirst, zero_add] using hsecond
    · right
      constructor
      · simp [Complex.add_im, hfirst, hsecond]
      · simpa only [Complex.add_re] using add_neg hfirstReal hsecondReal

theorem centralCharge_of_sum_in_positive_cone
    {K : Type*} [AddCommGroup K]
    (centralCharge : K →+ ℂ)
    (first second : K)
    (hfirst : IsPositiveCentralCharge (centralCharge first))
    (hsecond : IsPositiveCentralCharge (centralCharge second)) :
    IsPositiveCentralCharge (centralCharge (first + second)) := by
  rw [map_add]
  exact positiveCentralCharge_add _ _ hfirst hsecond

end PaperProgress

namespace PaperProgress

theorem positiveCentralCharge_three
    (first second third : ℂ)
    (hfirst : IsPositiveCentralCharge first)
    (hsecond : IsPositiveCentralCharge second)
    (hthird : IsPositiveCentralCharge third) :
    IsPositiveCentralCharge (first + second + third) := by
  exact positiveCentralCharge_add _ _
    (positiveCentralCharge_add first second hfirst hsecond) hthird

theorem positiveCentralCharge_nonzero
    (value : ℂ) (hvalue : IsPositiveCentralCharge value) :
    value ≠ 0 := by
  intro hzero
  subst value
  rcases hvalue with hpositive | ⟨hzeroImag, hnegativeReal⟩
  · have : (0 : ℝ) < 0 := by simpa [IsPositiveCentralCharge] using hpositive
    exact (lt_irrefl (0 : ℝ)) this
  · have : (0 : ℝ) < 0 := by simpa [IsPositiveCentralCharge] using hnegativeReal
    exact (lt_irrefl (0 : ℝ)) this

end PaperProgress

namespace PaperProgress

theorem positiveCentralCharge_finset_sum
    {Index : Type*} [DecidableEq Index]
    (indices : Finset Index) (charge : Index → ℂ)
    (hnonempty : indices.Nonempty)
    (hpositive : ∀ index ∈ indices,
      IsPositiveCentralCharge (charge index)) :
    IsPositiveCentralCharge (∑ index ∈ indices, charge index) := by
  revert hnonempty hpositive
  induction indices using Finset.induction_on with
  | empty =>
      intro hnonempty _
      exact False.elim (Finset.not_nonempty_empty hnonempty)
  | @insert index rest hnot ih =>
      intro _ hpositive
      rw [Finset.sum_insert hnot]
      by_cases hrest : rest.Nonempty
      · apply positiveCentralCharge_add
        · exact hpositive index (by simp)
        · exact ih hrest (fun other hmem =>
            hpositive other (by simp [hmem]))
      · have hempty : rest = ∅ := Finset.not_nonempty_iff_eq_empty.mp hrest
        subst rest
        simpa using hpositive index (by simp)

theorem centralCharge_finite_sum_nonzero
    {K Index : Type*} [AddCommGroup K] [DecidableEq Index]
    (centralCharge : K →+ ℂ) (classes : Index → K)
    (indices : Finset Index) (hnonempty : indices.Nonempty)
    (hpositive : ∀ index ∈ indices,
      IsPositiveCentralCharge (centralCharge (classes index))) :
    centralCharge (∑ index ∈ indices, classes index) ≠ 0 := by
  rw [map_sum]
  exact positiveCentralCharge_nonzero _
    (positiveCentralCharge_finset_sum indices
      (fun index => centralCharge (classes index)) hnonempty hpositive)

end PaperProgress
