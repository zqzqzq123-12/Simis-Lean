import Mathlib

namespace PaperExtension

def node_n0027_vassilievSkeinLaw
    {Diagram : Type*} (invariant : Diagram → ℤ)
    (singular positive negative : Diagram) : Prop :=
  invariant singular = invariant positive - invariant negative

end PaperExtension

namespace PaperProgress

theorem skein_positive_eq_singular_add_negative
    {Diagram : Type*} (invariant : Diagram → ℤ)
    (singular positive negative : Diagram)
    (hskein : PaperExtension.node_n0027_vassilievSkeinLaw
      invariant singular positive negative) :
    invariant positive = invariant singular + invariant negative := by
  change invariant singular = invariant positive - invariant negative at hskein
  omega

end PaperProgress

namespace PaperProgress

theorem skeinLaw_add
    {Diagram : Type*} (first second : Diagram → ℤ)
    (singular positive negative : Diagram)
    (hfirst : PaperExtension.node_n0027_vassilievSkeinLaw
      first singular positive negative)
    (hsecond : PaperExtension.node_n0027_vassilievSkeinLaw
      second singular positive negative) :
    PaperExtension.node_n0027_vassilievSkeinLaw
      (fun diagram => first diagram + second diagram)
      singular positive negative := by
  change first singular = first positive - first negative at hfirst
  change second singular = second positive - second negative at hsecond
  change first singular + second singular =
    first positive + second positive - (first negative + second negative)
  omega

end PaperProgress

namespace PaperProgress

theorem two_vertices_skein_expansion
    {Diagram : Type*} (invariant : Diagram → ℤ)
    (both firstPositive firstNegative positivePositive positiveNegative
      negativePositive negativeNegative : Diagram)
    (hfirst : PaperExtension.node_n0027_vassilievSkeinLaw
      invariant both firstPositive firstNegative)
    (hsecondPositive : PaperExtension.node_n0027_vassilievSkeinLaw
      invariant firstPositive positivePositive positiveNegative)
    (hsecondNegative : PaperExtension.node_n0027_vassilievSkeinLaw
      invariant firstNegative negativePositive negativeNegative) :
    invariant both = invariant positivePositive - invariant positiveNegative -
      invariant negativePositive + invariant negativeNegative := by
  change invariant both = invariant firstPositive - invariant firstNegative at hfirst
  change invariant firstPositive =
    invariant positivePositive - invariant positiveNegative at hsecondPositive
  change invariant firstNegative =
    invariant negativePositive - invariant negativeNegative at hsecondNegative
  omega

end PaperProgress

namespace PaperProgress

inductive SkeinTree (Diagram : Type*) where
  | leaf (diagram : Diagram)
  | branch (singular : Diagram)
      (positive negative : SkeinTree Diagram)

namespace SkeinTree

def root {Diagram : Type*} : SkeinTree Diagram → Diagram
  | leaf diagram => diagram
  | branch singular _ _ => singular

def valid {Diagram : Type*} (invariant : Diagram → ℤ) :
    SkeinTree Diagram → Prop
  | leaf _ => True
  | branch singular positive negative =>
    PaperExtension.node_n0027_vassilievSkeinLaw invariant
      singular positive.root negative.root ∧
      positive.valid invariant ∧ negative.valid invariant

def alternatingValue {Diagram : Type*} (invariant : Diagram → ℤ) :
    SkeinTree Diagram → ℤ
  | leaf diagram => invariant diagram
  | branch _ positive negative =>
    positive.alternatingValue invariant -
      negative.alternatingValue invariant

theorem valid_tree_expansion {Diagram : Type*}
    (invariant : Diagram → ℤ) (tree : SkeinTree Diagram) :
    tree.valid invariant →
      invariant tree.root = tree.alternatingValue invariant := by
  induction tree with
  | leaf diagram =>
    intro hvalid
    rfl
  | branch singular positive negative ihPositive ihNegative =>
    intro hvalid
    rcases hvalid with ⟨hskein, hpos, hneg⟩
    change invariant singular =
      positive.alternatingValue invariant -
        negative.alternatingValue invariant
    change invariant singular =
      invariant positive.root - invariant negative.root at hskein
    rw [hskein, ihPositive hpos, ihNegative hneg]

end SkeinTree
end PaperProgress

namespace PaperProgress.SkeinTree

theorem alternatingValue_add
    {Diagram : Type*} (first second : Diagram → ℤ)
    (tree : SkeinTree Diagram) :
    tree.alternatingValue (fun diagram => first diagram + second diagram) =
      tree.alternatingValue first + tree.alternatingValue second := by
  induction tree with
  | leaf diagram => rfl
  | branch singular positive negative ihPositive ihNegative =>
      simp only [alternatingValue, ihPositive, ihNegative]
      omega

theorem valid_add
    {Diagram : Type*} (first second : Diagram → ℤ)
    (tree : SkeinTree Diagram)
    (hfirst : tree.valid first) (hsecond : tree.valid second) :
    tree.valid (fun diagram => first diagram + second diagram) := by
  induction tree with
  | leaf diagram => trivial
  | branch singular positive negative ihPositive ihNegative =>
      rcases hfirst with ⟨hfirstSkein, hfirstPositive, hfirstNegative⟩
      rcases hsecond with ⟨hsecondSkein, hsecondPositive, hsecondNegative⟩
      exact ⟨PaperProgress.skeinLaw_add first second singular
          positive.root negative.root hfirstSkein hsecondSkein,
        ihPositive hfirstPositive hsecondPositive,
        ihNegative hfirstNegative hsecondNegative⟩

end PaperProgress.SkeinTree

namespace PaperProgress

theorem skeinLaw_integer_scale
    {Diagram : Type*} (invariant : Diagram → ℤ) (scale : ℤ)
    (singular positive negative : Diagram)
    (hskein : PaperExtension.node_n0027_vassilievSkeinLaw
      invariant singular positive negative) :
    PaperExtension.node_n0027_vassilievSkeinLaw
      (fun diagram => scale * invariant diagram)
      singular positive negative := by
  change invariant singular = invariant positive - invariant negative at hskein
  change scale * invariant singular =
    scale * invariant positive - scale * invariant negative
  rw [hskein]
  ring

end PaperProgress

namespace PaperProgress.SkeinTree

theorem alternatingValue_integer_scale
    {Diagram : Type*} (invariant : Diagram → ℤ)
    (scale : ℤ) (tree : SkeinTree Diagram) :
    tree.alternatingValue (fun diagram => scale * invariant diagram) =
      scale * tree.alternatingValue invariant := by
  induction tree with
  | leaf diagram => rfl
  | branch singular positive negative ihPositive ihNegative =>
      simp only [alternatingValue, ihPositive, ihNegative]
      ring

theorem valid_integer_scale
    {Diagram : Type*} (invariant : Diagram → ℤ)
    (scale : ℤ) (tree : SkeinTree Diagram)
    (hvalid : tree.valid invariant) :
    tree.valid (fun diagram => scale * invariant diagram) := by
  induction tree with
  | leaf diagram => trivial
  | branch singular positive negative ihPositive ihNegative =>
      rcases hvalid with ⟨hskein, hpositive, hnegative⟩
      exact ⟨PaperProgress.skeinLaw_integer_scale invariant scale singular
          positive.root negative.root hskein,
        ihPositive hpositive, ihNegative hnegative⟩

end PaperProgress.SkeinTree
