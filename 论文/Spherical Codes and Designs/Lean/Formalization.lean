import Mathlib

namespace Source_020

def hf_n0016 (α : Type*) [NormedAddCommGroup α] [InnerProductSpace ℝ α] (A : Set ℝ) : Set α → Prop := (
  fun X => X.Nonempty ∧ (∀ x ∈ X, ‖x‖ = 1) ∧ ∀ x ∈ X, ∀ y ∈ X, x ≠ y → @inner ℝ α _ x y ∈ A
)

end Source_020

namespace Source_022

def hf_n0032 (A : Finset ℝ) (F : Polynomial ℝ) : Prop := (
  F.eval 1 = 1 ∧ ∀ a ∈ A, F.eval a = 0
)

end Source_022

namespace PaperExtension

def node_n0017_compatible
    (polynomial : ℝ → ℝ) (innerProducts : Set ℝ) : Prop :=
  ∀ value ∈ innerProducts, polynomial value ≤ 0

end PaperExtension


namespace PaperProgress

theorem compatible_offDiagonal_sum_nonpos
    {Code : Type*} [DecidableEq Code] (points : Finset Code)
    (polynomial : ℝ → ℝ) (innerProducts : Set ℝ)
    (inner : Code → Code → ℝ)
    (hcompatible : PaperExtension.node_n0017_compatible polynomial innerProducts)
    (hinner : ∀ x ∈ points, ∀ y ∈ points, x ≠ y → inner x y ∈ innerProducts) :
    ∑ x ∈ points, ∑ y ∈ points,
      (if x = y then 0 else polynomial (inner x y)) ≤ 0 := by
  apply Finset.sum_nonpos
  intro x hx
  apply Finset.sum_nonpos
  intro y hy
  by_cases hxy : x = y
  · simp [hxy]
  · simpa [hxy] using hcompatible (inner x y) (hinner x hx y hy hxy)

end PaperProgress

namespace PaperProgress

theorem compatible_total_sum_le_diagonal
    {Code : Type*} [DecidableEq Code] (points : Finset Code)
    (polynomial : ℝ → ℝ) (innerProducts : Set ℝ)
    (inner : Code → Code → ℝ)
    (hcompatible : PaperExtension.node_n0017_compatible polynomial innerProducts)
    (hinner : ∀ x ∈ points, ∀ y ∈ points, x ≠ y → inner x y ∈ innerProducts)
    (hdiagonal : ∀ x ∈ points, polynomial (inner x x) = polynomial 1) :
    (∑ x ∈ points, ∑ y ∈ points, polynomial (inner x y)) ≤
      (points.card : ℝ) * polynomial 1 := by
  have hrow (x : Code) (hx : x ∈ points) :
      (∑ y ∈ points, polynomial (inner x y)) ≤ polynomial 1 := by
    calc
      _ ≤ ∑ y ∈ points, if x = y then polynomial 1 else 0 := by
        apply Finset.sum_le_sum
        intro y hy
        by_cases hxy : x = y
        · subst y
          simpa using le_of_eq (hdiagonal x hx)
        · simpa [hxy] using hcompatible (inner x y) (hinner x hx y hy hxy)
      _ = polynomial 1 := by simp [hx]
  calc
    _ ≤ ∑ x ∈ points, polynomial 1 := by
      apply Finset.sum_le_sum
      intro x hx
      exact hrow x hx
    _ = (points.card : ℝ) * polynomial 1 := by simp

end PaperProgress

namespace PaperProgress

theorem linearProgramming_cardinality_bound
    {Code : Type*} [DecidableEq Code]
    (points : Finset Code) (hnonempty : points.Nonempty)
    (polynomial : ℝ → ℝ) (innerProducts : Set ℝ)
    (inner : Code → Code → ℝ) (constantCoefficient : ℝ)
    (hpositive : 0 < constantCoefficient)
    (hcompatible : PaperExtension.node_n0017_compatible polynomial innerProducts)
    (hinner : ∀ x ∈ points, ∀ y ∈ points, x ≠ y → inner x y ∈ innerProducts)
    (hdiagonal : ∀ x ∈ points, polynomial (inner x x) = polynomial 1)
    (hgegenbauerLower :
      constantCoefficient * (points.card : ℝ) ^ 2 ≤
        ∑ x ∈ points, ∑ y ∈ points, polynomial (inner x y)) :
    (points.card : ℝ) ≤ polynomial 1 / constantCoefficient := by
  have hupper := compatible_total_sum_le_diagonal
    points polynomial innerProducts inner hcompatible hinner hdiagonal
  have hcard : 0 < (points.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hnonempty
  have hchain :
      constantCoefficient * (points.card : ℝ) ^ 2 ≤
        (points.card : ℝ) * polynomial 1 :=
    le_trans hgegenbauerLower hupper
  have hmul :
      (points.card : ℝ) * (constantCoefficient * (points.card : ℝ)) ≤
        (points.card : ℝ) * polynomial 1 := by
    nlinarith [hchain]
  have hbound : constantCoefficient * (points.card : ℝ) ≤ polynomial 1 :=
    le_of_mul_le_mul_left hmul hcard
  apply (le_div_iff₀ hpositive).2
  nlinarith [hbound]

end PaperProgress

namespace PaperProgress

theorem linearProgramming_bound_from_Gegenbauer_expansion
    {Code : Type*} [DecidableEq Code]
    (points : Finset Code) (hnonempty : points.Nonempty)
    (polynomial : ℝ → ℝ) (innerProducts : Set ℝ)
    (inner : Code → Code → ℝ) (constantCoefficient : ℝ)
    (modes : Finset ℕ) (coefficient harmonicMoment : ℕ → ℝ)
    (hpositive : 0 < constantCoefficient)
    (hcoefficient : ∀ mode ∈ modes, 0 ≤ coefficient mode)
    (hcompatible : PaperExtension.node_n0017_compatible polynomial innerProducts)
    (hinner : ∀ x ∈ points, ∀ y ∈ points, x ≠ y → inner x y ∈ innerProducts)
    (hdiagonal : ∀ x ∈ points, polynomial (inner x x) = polynomial 1)
    (hexpansion :
      (∑ x ∈ points, ∑ y ∈ points, polynomial (inner x y)) =
        constantCoefficient * (points.card : ℝ) ^ 2 +
          ∑ mode ∈ modes, coefficient mode * harmonicMoment mode ^ 2) :
    (points.card : ℝ) ≤ polynomial 1 / constantCoefficient := by
  have hnonnegative :
      0 ≤ ∑ mode ∈ modes, coefficient mode * harmonicMoment mode ^ 2 := by
    apply Finset.sum_nonneg
    intro mode hmode
    exact mul_nonneg (hcoefficient mode hmode) (sq_nonneg _)
  apply linearProgramming_cardinality_bound points hnonempty polynomial
    innerProducts inner constantCoefficient hpositive hcompatible hinner hdiagonal
  rw [hexpansion]
  linarith

end PaperProgress

namespace PaperProgress

theorem weighted_feature_double_sum
    {Code : Type*} (points : Finset Code)
    (coefficient : ℝ) (feature : Code → ℝ) :
    (∑ x ∈ points, ∑ y ∈ points, coefficient * feature x * feature y) =
      coefficient * (∑ x ∈ points, feature x) ^ 2 := by
  calc
    _ = (∑ x ∈ points, coefficient * feature x) *
        (∑ y ∈ points, feature y) := by
          simp only [Finset.sum_mul_sum, mul_assoc]
    _ = coefficient * (∑ x ∈ points, feature x) ^ 2 := by
      simp only [← Finset.mul_sum, pow_two]
      ring

end PaperProgress

namespace PaperProgress

theorem finite_feature_expansion_double_sum
    {Code : Type*} (points : Finset Code)
    (modes : Finset ℕ) (polynomial : ℝ → ℝ)
    (inner : Code → Code → ℝ) (constantCoefficient : ℝ)
    (coefficient : ℕ → ℝ) (feature : ℕ → Code → ℝ)
    (hpointwise : ∀ x ∈ points, ∀ y ∈ points,
      polynomial (inner x y) = constantCoefficient +
        ∑ mode ∈ modes,
          coefficient mode * feature mode x * feature mode y) :
    (∑ x ∈ points, ∑ y ∈ points, polynomial (inner x y)) =
      constantCoefficient * (points.card : ℝ) ^ 2 +
        ∑ mode ∈ modes,
          coefficient mode * (∑ x ∈ points, feature mode x) ^ 2 := by
  have hconstant :
      (∑ x ∈ points, ∑ y ∈ points, constantCoefficient) =
        constantCoefficient * (points.card : ℝ) ^ 2 := by
    simp
    ring
  have hswap :
      (∑ x ∈ points, ∑ y ∈ points, ∑ mode ∈ modes,
        coefficient mode * feature mode x * feature mode y) =
      ∑ mode ∈ modes, ∑ x ∈ points, ∑ y ∈ points,
        coefficient mode * feature mode x * feature mode y := by
    calc
      _ = ∑ x ∈ points, ∑ mode ∈ modes, ∑ y ∈ points,
            coefficient mode * feature mode x * feature mode y := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [Finset.sum_comm]
      _ = _ := by rw [Finset.sum_comm]
  calc
    _ = ∑ x ∈ points, ∑ y ∈ points,
          (constantCoefficient + ∑ mode ∈ modes,
            coefficient mode * feature mode x * feature mode y) := by
      apply Finset.sum_congr rfl
      intro x hx
      apply Finset.sum_congr rfl
      intro y hy
      exact hpointwise x hx y hy
    _ = (∑ x ∈ points, ∑ y ∈ points, constantCoefficient) +
          (∑ x ∈ points, ∑ y ∈ points, ∑ mode ∈ modes,
            coefficient mode * feature mode x * feature mode y) := by
      simp only [Finset.sum_add_distrib]
    _ = constantCoefficient * (points.card : ℝ) ^ 2 +
          ∑ mode ∈ modes,
            coefficient mode * (∑ x ∈ points, feature mode x) ^ 2 := by
      rw [hconstant, hswap]
      apply congrArg (fun t : ℝ => constantCoefficient * (points.card : ℝ) ^ 2 + t)
      apply Finset.sum_congr rfl
      intro mode hmode
      exact weighted_feature_double_sum points (coefficient mode) (feature mode)

end PaperProgress

namespace PaperProgress

theorem linearProgramming_bound_from_pointwise_features
    {Code : Type*} [DecidableEq Code]
    (points : Finset Code) (hnonempty : points.Nonempty)
    (polynomial : ℝ → ℝ) (innerProducts : Set ℝ)
    (inner : Code → Code → ℝ) (constantCoefficient : ℝ)
    (modes : Finset ℕ) (coefficient : ℕ → ℝ)
    (feature : ℕ → Code → ℝ)
    (hpositive : 0 < constantCoefficient)
    (hcoefficient : ∀ mode ∈ modes, 0 ≤ coefficient mode)
    (hcompatible : PaperExtension.node_n0017_compatible polynomial innerProducts)
    (hinner : ∀ x ∈ points, ∀ y ∈ points, x ≠ y → inner x y ∈ innerProducts)
    (hdiagonal : ∀ x ∈ points, polynomial (inner x x) = polynomial 1)
    (hpointwise : ∀ x ∈ points, ∀ y ∈ points,
      polynomial (inner x y) = constantCoefficient +
        ∑ mode ∈ modes,
          coefficient mode * feature mode x * feature mode y) :
    (points.card : ℝ) ≤ polynomial 1 / constantCoefficient := by
  apply linearProgramming_bound_from_Gegenbauer_expansion
    points hnonempty polynomial innerProducts inner constantCoefficient
    modes coefficient (fun mode => ∑ x ∈ points, feature mode x)
    hpositive hcoefficient hcompatible hinner hdiagonal
  exact finite_feature_expansion_double_sum
    points modes polynomial inner constantCoefficient coefficient feature hpointwise

end PaperProgress

namespace PaperProgress

theorem linearProgramming_bound_for_spherical_code
    {Code : Type*} [NormedAddCommGroup Code] [InnerProductSpace ℝ Code]
    [DecidableEq Code] (points : Finset Code) (hnonempty : points.Nonempty)
    (innerProducts : Set ℝ)
    (hcode : Source_020.hf_n0016 Code innerProducts (points : Set Code))
    (polynomial : ℝ → ℝ) (constantCoefficient : ℝ)
    (modes : Finset ℕ) (coefficient : ℕ → ℝ)
    (feature : ℕ → Code → ℝ)
    (hpositive : 0 < constantCoefficient)
    (hcoefficient : ∀ mode ∈ modes, 0 ≤ coefficient mode)
    (hcompatible : PaperExtension.node_n0017_compatible polynomial innerProducts)
    (hpointwise : ∀ x ∈ points, ∀ y ∈ points,
      polynomial (inner ℝ x y) = constantCoefficient +
        ∑ mode ∈ modes,
          coefficient mode * feature mode x * feature mode y) :
    (points.card : ℝ) ≤ polynomial 1 / constantCoefficient := by
  rcases hcode with ⟨_, hunit, hinner⟩
  apply linearProgramming_bound_from_pointwise_features
    points hnonempty polynomial innerProducts (inner ℝ)
    constantCoefficient modes coefficient feature hpositive hcoefficient hcompatible
  · intro x hx y hy hxy
    exact hinner x (by simpa using hx) y (by simpa using hy) hxy
  · intro x hx
    have hnorm : ‖x‖ = 1 := hunit x (by simpa using hx)
    rw [real_inner_self_eq_norm_sq, hnorm]
    norm_num
  · exact hpointwise

end PaperProgress

namespace PaperProgress

theorem spherical_code_gram_sum_nonnegative
    {Code : Type*} [NormedAddCommGroup Code] [InnerProductSpace ℝ Code]
    (points : Finset Code) :
    0 ≤ ∑ x ∈ points, ∑ y ∈ points, inner ℝ x y := by
  have hexpand :
      (∑ x ∈ points, ∑ y ∈ points, inner ℝ x y) =
        inner ℝ (∑ x ∈ points, x) (∑ y ∈ points, y) := by
    rw [sum_inner]
    apply Finset.sum_congr rfl
    intro x hx
    rw [inner_sum]
  rw [hexpand]
  exact real_inner_self_nonneg

end PaperProgress

namespace PaperProgress

theorem spherical_code_negative_inner_cardinality_bound
    {Code : Type*} [NormedAddCommGroup Code] [InnerProductSpace ℝ Code]
    [DecidableEq Code] (points : Finset Code) (hnonempty : points.Nonempty)
    (a : ℝ) (ha : a < 0)
    (hcode : Source_020.hf_n0016 Code (Set.Iic a) (points : Set Code)) :
    (points.card : ℝ) ≤ (1 - a) / (-a) := by
  rcases hcode with ⟨_, hunit, hinner⟩
  apply linearProgramming_cardinality_bound points hnonempty
    (fun t => t - a) (Set.Iic a) (inner ℝ) (-a)
  · linarith
  · intro value hv
    exact sub_nonpos.mpr hv
  · intro x hx y hy hxy
    exact hinner x (by simpa using hx) y (by simpa using hy) hxy
  · intro x hx
    have hnorm : ‖x‖ = 1 := hunit x (by simpa using hx)
    rw [real_inner_self_eq_norm_sq, hnorm]
    norm_num
  · have hgram := spherical_code_gram_sum_nonnegative points
    have hidentity :
        (∑ x ∈ points, ∑ y ∈ points, (inner ℝ x y - a)) =
          (∑ x ∈ points, ∑ y ∈ points, inner ℝ x y) -
            a * (points.card : ℝ) ^ 2 := by
      simp [Finset.sum_sub_distrib]
      ring
    rw [hidentity]
    nlinarith

end PaperProgress

namespace PaperProgress

theorem spherical_code_simplex_cardinality_bound
    {Code : Type*} [NormedAddCommGroup Code] [InnerProductSpace ℝ Code]
    [DecidableEq Code] (points : Finset Code) (hnonempty : points.Nonempty)
    (dimension : ℕ) (hpositive : 0 < dimension)
    (hcode : Source_020.hf_n0016 Code
      (Set.Iic (-1 / (dimension : ℝ))) (points : Set Code)) :
    points.card ≤ dimension + 1 := by
  have hreal : 0 < (dimension : ℝ) := by exact_mod_cast hpositive
  have hnegative : (-1 / (dimension : ℝ)) < 0 :=
    div_neg_of_neg_of_pos (by norm_num) hreal
  have hbound := spherical_code_negative_inner_cardinality_bound
    points hnonempty (-1 / (dimension : ℝ)) hnegative hcode
  have hratio :
      (1 - (-1 / (dimension : ℝ))) / (-(-1 / (dimension : ℝ))) =
        (dimension : ℝ) + 1 := by
    field_simp [ne_of_gt hreal]
    ring
  rw [hratio] at hbound
  exact_mod_cast hbound

end PaperProgress

namespace PaperProgress

theorem linearProgramming_equality_forces_harmonic_vanishing
    {Code : Type*} [DecidableEq Code]
    (points : Finset Code) (hnonempty : points.Nonempty)
    (polynomial : ℝ → ℝ) (innerProducts : Set ℝ)
    (inner : Code → Code → ℝ) (constantCoefficient : ℝ)
    (modes : Finset ℕ) (coefficient : ℕ → ℝ)
    (feature : ℕ → Code → ℝ)
    (hpositive : 0 < constantCoefficient)
    (hcoefficient : ∀ mode ∈ modes, 0 ≤ coefficient mode)
    (hcompatible : PaperExtension.node_n0017_compatible polynomial innerProducts)
    (hinner : ∀ x ∈ points, ∀ y ∈ points, x ≠ y → inner x y ∈ innerProducts)
    (hdiagonal : ∀ x ∈ points, polynomial (inner x x) = polynomial 1)
    (hpointwise : ∀ x ∈ points, ∀ y ∈ points,
      polynomial (inner x y) = constantCoefficient +
        ∑ mode ∈ modes,
          coefficient mode * feature mode x * feature mode y)
    (hequality : (points.card : ℝ) = polynomial 1 / constantCoefficient)
    (mode : ℕ) (hmode : mode ∈ modes)
    (hmodePositive : 0 < coefficient mode) :
    (∑ x ∈ points, feature mode x) = 0 := by
  have hlinear : (points.card : ℝ) * constantCoefficient = polynomial 1 :=
    (eq_div_iff (ne_of_gt hpositive)).mp hequality
  have hdiageq :
      constantCoefficient * (points.card : ℝ) ^ 2 =
        (points.card : ℝ) * polynomial 1 := by
    calc
      _ = (points.card : ℝ) *
            ((points.card : ℝ) * constantCoefficient) := by ring
      _ = (points.card : ℝ) * polynomial 1 := by rw [hlinear]
  have hexpansion := finite_feature_expansion_double_sum
    points modes polynomial inner constantCoefficient coefficient feature hpointwise
  have hupper := compatible_total_sum_le_diagonal
    points polynomial innerProducts inner hcompatible hinner hdiagonal
  rw [hexpansion, hdiageq] at hupper
  have hsumzero :
      (∑ k ∈ modes,
        coefficient k * (∑ x ∈ points, feature k x) ^ 2) = 0 := by
    have hnonneg : 0 ≤ ∑ k ∈ modes,
        coefficient k * (∑ x ∈ points, feature k x) ^ 2 := by
      apply Finset.sum_nonneg
      intro k hk
      exact mul_nonneg (hcoefficient k hk) (sq_nonneg _)
    linarith
  have htermzero :
      coefficient mode * (∑ x ∈ points, feature mode x) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg
      (fun k hk => mul_nonneg (hcoefficient k hk) (sq_nonneg _))).mp
      hsumzero mode hmode
  have hsquare : (∑ x ∈ points, feature mode x) ^ 2 = 0 :=
    (mul_eq_zero.mp htermzero).resolve_left (ne_of_gt hmodePositive)
  exact sq_eq_zero_iff.mp hsquare

end PaperProgress

namespace PaperProgress

theorem linearProgramming_equality_forces_offDiagonal_zero
    {Code : Type*} [DecidableEq Code]
    (points : Finset Code) (polynomial : ℝ → ℝ)
    (innerProducts : Set ℝ) (inner : Code → Code → ℝ)
    (constantCoefficient : ℝ) (hpositive : 0 < constantCoefficient)
    (hcompatible : PaperExtension.node_n0017_compatible polynomial innerProducts)
    (hinner : ∀ x ∈ points, ∀ y ∈ points, x ≠ y → inner x y ∈ innerProducts)
    (hdiagonal : ∀ x ∈ points, polynomial (inner x x) = polynomial 1)
    (hlower : constantCoefficient * (points.card : ℝ) ^ 2 ≤
      ∑ x ∈ points, ∑ y ∈ points, polynomial (inner x y))
    (hequality : (points.card : ℝ) = polynomial 1 / constantCoefficient)
    (first : Code) (hfirst : first ∈ points)
    (second : Code) (hsecond : second ∈ points)
    (hdistinct : first ≠ second) :
    polynomial (inner first second) = 0 := by
  have hlinear : (points.card : ℝ) * constantCoefficient = polynomial 1 :=
    (eq_div_iff (ne_of_gt hpositive)).mp hequality
  have hdiageq : constantCoefficient * (points.card : ℝ) ^ 2 =
      (points.card : ℝ) * polynomial 1 := by
    calc
      _ = (points.card : ℝ) *
            ((points.card : ℝ) * constantCoefficient) := by ring
      _ = (points.card : ℝ) * polynomial 1 := by rw [hlinear]
  have hupper := compatible_total_sum_le_diagonal
    points polynomial innerProducts inner hcompatible hinner hdiagonal
  have htotal :
      (∑ x ∈ points, ∑ y ∈ points, polynomial (inner x y)) =
        (points.card : ℝ) * polynomial 1 := by
    apply le_antisymm hupper
    rw [← hdiageq]
    exact hlower
  have hdecomp :
      (∑ x ∈ points, ∑ y ∈ points, polynomial (inner x y)) =
        (points.card : ℝ) * polynomial 1 +
          (∑ x ∈ points, ∑ y ∈ points,
            if x = y then 0 else polynomial (inner x y)) := by
    calc
      _ = ∑ x ∈ points, ∑ y ∈ points,
            ((if x = y then polynomial 1 else 0) +
              (if x = y then 0 else polynomial (inner x y))) := by
        apply Finset.sum_congr rfl
        intro x hx
        apply Finset.sum_congr rfl
        intro y hy
        by_cases hxy : x = y
        · subst y
          simp [hdiagonal x hx]
        · simp [hxy]
      _ = (∑ x ∈ points, ∑ y ∈ points,
            if x = y then polynomial 1 else 0) +
          (∑ x ∈ points, ∑ y ∈ points,
            if x = y then 0 else polynomial (inner x y)) := by
              simp only [Finset.sum_add_distrib]
      _ = (points.card : ℝ) * polynomial 1 + _ := by
        congr 1
        simp
  have hoffzero :
      (∑ x ∈ points, ∑ y ∈ points,
        if x = y then 0 else polynomial (inner x y)) = 0 := by
    rw [htotal] at hdecomp
    linarith
  have hnonpos (x : Code) (hx : x ∈ points)
      (y : Code) (hy : y ∈ points) :
      (if x = y then 0 else polynomial (inner x y)) ≤ 0 := by
    by_cases hxy : x = y
    · simp [hxy]
    · simpa [hxy] using hcompatible (inner x y)
        (hinner x hx y hy hxy)
  have hrowzero (x : Code) (hx : x ∈ points) :
      (∑ y ∈ points,
        if x = y then 0 else polynomial (inner x y)) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonpos
      (fun x hx => Finset.sum_nonpos
        (fun y hy => hnonpos x hx y hy))).mp hoffzero x hx
  have hentryzero :=
    (Finset.sum_eq_zero_iff_of_nonpos
      (fun y hy => hnonpos first hfirst y hy)).mp
      (hrowzero first hfirst) second hsecond
  simpa [hdistinct] using hentryzero

end PaperProgress

namespace PaperProgress

theorem linearProgramming_conditions_force_equality
    {Code : Type*} [DecidableEq Code]
    (points : Finset Code) (hnonempty : points.Nonempty)
    (polynomial : ℝ → ℝ) (inner : Code → Code → ℝ)
    (constantCoefficient : ℝ) (hpositive : 0 < constantCoefficient)
    (modes : Finset ℕ) (coefficient : ℕ → ℝ)
    (feature : ℕ → Code → ℝ)
    (hcoefficient : ∀ mode ∈ modes, 0 ≤ coefficient mode)
    (hdiagonal : ∀ x ∈ points, polynomial (inner x x) = polynomial 1)
    (hpointwise : ∀ x ∈ points, ∀ y ∈ points,
      polynomial (inner x y) = constantCoefficient +
        ∑ mode ∈ modes,
          coefficient mode * feature mode x * feature mode y)
    (hoffDiagonal : ∀ x ∈ points, ∀ y ∈ points,
      x ≠ y → polynomial (inner x y) = 0)
    (hmodeZero : ∀ mode ∈ modes, 0 < coefficient mode →
      (∑ x ∈ points, feature mode x) = 0) :
    (points.card : ℝ) = polynomial 1 / constantCoefficient := by
  have hrow (x : Code) (hx : x ∈ points) :
      (∑ y ∈ points, polynomial (inner x y)) = polynomial 1 := by
    calc
      _ = ∑ y ∈ points, if x = y then polynomial 1 else 0 := by
        apply Finset.sum_congr rfl
        intro y hy
        by_cases hxy : x = y
        · subst y
          simp [hdiagonal x hx]
        · simp [hxy, hoffDiagonal x hx y hy hxy]
      _ = polynomial 1 := by simp [hx]
  have htotal :
      (∑ x ∈ points, ∑ y ∈ points, polynomial (inner x y)) =
        (points.card : ℝ) * polynomial 1 := by
    calc
      _ = ∑ x ∈ points, polynomial 1 := by
        apply Finset.sum_congr rfl
        intro x hx
        exact hrow x hx
      _ = (points.card : ℝ) * polynomial 1 := by simp
  have hsumzero :
      (∑ mode ∈ modes,
        coefficient mode * (∑ x ∈ points, feature mode x) ^ 2) = 0 := by
    apply Finset.sum_eq_zero
    intro mode hmode
    rcases (hcoefficient mode hmode).eq_or_lt with hzero | hpositiveMode
    · simp [hzero.symm]
    · simp [hmodeZero mode hmode hpositiveMode]
  have hexpansion := finite_feature_expansion_double_sum
    points modes polynomial inner constantCoefficient coefficient feature hpointwise
  rw [hsumzero, add_zero] at hexpansion
  have hNpos : 0 < (points.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hnonempty
  have hNne : (points.card : ℝ) ≠ 0 := ne_of_gt hNpos
  have hmul : (points.card : ℝ) *
      (constantCoefficient * (points.card : ℝ)) =
        (points.card : ℝ) * polynomial 1 := by
    calc
      _ = constantCoefficient * (points.card : ℝ) ^ 2 := by ring
      _ = ∑ x ∈ points, ∑ y ∈ points, polynomial (inner x y) :=
        hexpansion.symm
      _ = (points.card : ℝ) * polynomial 1 := htotal
  have hlinear : constantCoefficient * (points.card : ℝ) = polynomial 1 :=
    (mul_left_cancel₀ hNne hmul)
  apply (eq_div_iff (ne_of_gt hpositive)).mpr
  calc
    (points.card : ℝ) * constantCoefficient =
        constantCoefficient * (points.card : ℝ) := by ring
    _ = polynomial 1 := hlinear

end PaperProgress

namespace PaperProgress

theorem linearProgramming_equality_iff_conditions
    {Code : Type*} [DecidableEq Code]
    (points : Finset Code) (hnonempty : points.Nonempty)
    (polynomial : ℝ → ℝ) (innerProducts : Set ℝ)
    (inner : Code → Code → ℝ) (constantCoefficient : ℝ)
    (modes : Finset ℕ) (coefficient : ℕ → ℝ)
    (feature : ℕ → Code → ℝ)
    (hpositive : 0 < constantCoefficient)
    (hcoefficient : ∀ mode ∈ modes, 0 ≤ coefficient mode)
    (hcompatible : PaperExtension.node_n0017_compatible polynomial innerProducts)
    (hinner : ∀ x ∈ points, ∀ y ∈ points, x ≠ y → inner x y ∈ innerProducts)
    (hdiagonal : ∀ x ∈ points, polynomial (inner x x) = polynomial 1)
    (hpointwise : ∀ x ∈ points, ∀ y ∈ points,
      polynomial (inner x y) = constantCoefficient +
        ∑ mode ∈ modes,
          coefficient mode * feature mode x * feature mode y) :
    ((points.card : ℝ) = polynomial 1 / constantCoefficient) ↔
      (∀ x ∈ points, ∀ y ∈ points,
        x ≠ y → polynomial (inner x y) = 0) ∧
      (∀ mode ∈ modes, 0 < coefficient mode →
        (∑ x ∈ points, feature mode x) = 0) := by
  constructor
  · intro hequality
    have hexpansion := finite_feature_expansion_double_sum
      points modes polynomial inner constantCoefficient coefficient feature hpointwise
    have hnonnegative :
        0 ≤ ∑ mode ∈ modes,
          coefficient mode * (∑ x ∈ points, feature mode x) ^ 2 := by
      apply Finset.sum_nonneg
      intro mode hmode
      exact mul_nonneg (hcoefficient mode hmode) (sq_nonneg _)
    have hlower :
        constantCoefficient * (points.card : ℝ) ^ 2 ≤
          ∑ x ∈ points, ∑ y ∈ points, polynomial (inner x y) := by
      rw [hexpansion]
      linarith
    constructor
    · intro first hfirst second hsecond hdistinct
      exact linearProgramming_equality_forces_offDiagonal_zero
        points polynomial innerProducts inner constantCoefficient
        hpositive hcompatible hinner hdiagonal hlower hequality
        first hfirst second hsecond hdistinct
    · intro mode hmode hmodePositive
      exact linearProgramming_equality_forces_harmonic_vanishing
        points hnonempty polynomial innerProducts inner constantCoefficient
        modes coefficient feature hpositive hcoefficient hcompatible hinner
        hdiagonal hpointwise hequality mode hmode hmodePositive
  · rintro ⟨hoffDiagonal, hmodeZero⟩
    exact linearProgramming_conditions_force_equality
      points hnonempty polynomial inner constantCoefficient hpositive
      modes coefficient feature hcoefficient hdiagonal hpointwise
      hoffDiagonal hmodeZero

end PaperProgress

namespace PaperProgress

theorem spherical_code_LP_equality_iff_conditions
    {Code : Type*} [NormedAddCommGroup Code] [InnerProductSpace ℝ Code]
    [DecidableEq Code] (points : Finset Code) (hnonempty : points.Nonempty)
    (innerProducts : Set ℝ)
    (hcode : Source_020.hf_n0016 Code innerProducts (points : Set Code))
    (polynomial : ℝ → ℝ) (constantCoefficient : ℝ)
    (modes : Finset ℕ) (coefficient : ℕ → ℝ)
    (feature : ℕ → Code → ℝ)
    (hpositive : 0 < constantCoefficient)
    (hcoefficient : ∀ mode ∈ modes, 0 ≤ coefficient mode)
    (hcompatible : PaperExtension.node_n0017_compatible polynomial innerProducts)
    (hpointwise : ∀ x ∈ points, ∀ y ∈ points,
      polynomial (inner ℝ x y) = constantCoefficient +
        ∑ mode ∈ modes,
          coefficient mode * feature mode x * feature mode y) :
    ((points.card : ℝ) = polynomial 1 / constantCoefficient) ↔
      (∀ x ∈ points, ∀ y ∈ points,
        x ≠ y → polynomial (inner ℝ x y) = 0) ∧
      (∀ mode ∈ modes, 0 < coefficient mode →
        (∑ x ∈ points, feature mode x) = 0) := by
  rcases hcode with ⟨_, hunit, hinner⟩
  apply linearProgramming_equality_iff_conditions
    points hnonempty polynomial innerProducts (inner ℝ)
    constantCoefficient modes coefficient feature hpositive
    hcoefficient hcompatible
  · intro x hx y hy hxy
    exact hinner x (by simpa using hx) y (by simpa using hy) hxy
  · intro x hx
    have hnorm : ‖x‖ = 1 := hunit x (by simpa using hx)
    rw [real_inner_self_eq_norm_sq, hnorm]
    norm_num
  · exact hpointwise

end PaperProgress

namespace PaperProgress

theorem spherical_code_strict_LP_bound_of_nonzero_feature
    {Code : Type*} [NormedAddCommGroup Code] [InnerProductSpace ℝ Code]
    [DecidableEq Code] (points : Finset Code) (hnonempty : points.Nonempty)
    (innerProducts : Set ℝ)
    (hcode : Source_020.hf_n0016 Code innerProducts (points : Set Code))
    (polynomial : ℝ → ℝ) (constantCoefficient : ℝ)
    (modes : Finset ℕ) (coefficient : ℕ → ℝ)
    (feature : ℕ → Code → ℝ)
    (hpositive : 0 < constantCoefficient)
    (hcoefficient : ∀ mode ∈ modes, 0 ≤ coefficient mode)
    (hcompatible : PaperExtension.node_n0017_compatible polynomial innerProducts)
    (hpointwise : ∀ x ∈ points, ∀ y ∈ points,
      polynomial (inner ℝ x y) = constantCoefficient +
        ∑ mode ∈ modes,
          coefficient mode * feature mode x * feature mode y)
    (mode : ℕ) (hmode : mode ∈ modes) (hmodePositive : 0 < coefficient mode)
    (hfeature : ∑ x ∈ points, feature mode x ≠ 0) :
    (points.card : ℝ) < polynomial 1 / constantCoefficient := by
  have hbound := linearProgramming_bound_for_spherical_code
    points hnonempty innerProducts hcode polynomial constantCoefficient
    modes coefficient feature hpositive hcoefficient hcompatible hpointwise
  rcases lt_or_eq_of_le hbound with hlt | heq
  · exact hlt
  · have hconditions := (spherical_code_LP_equality_iff_conditions
      points hnonempty innerProducts hcode polynomial constantCoefficient
      modes coefficient feature hpositive hcoefficient hcompatible hpointwise).mp heq
    exact False.elim (hfeature (hconditions.2 mode hmode hmodePositive))

end PaperProgress

namespace PaperProgress

theorem spherical_code_strict_LP_bound_of_nonzero_off_diagonal
    {Code : Type*} [NormedAddCommGroup Code] [InnerProductSpace ℝ Code]
    [DecidableEq Code] (points : Finset Code) (hnonempty : points.Nonempty)
    (innerProducts : Set ℝ)
    (hcode : Source_020.hf_n0016 Code innerProducts (points : Set Code))
    (polynomial : ℝ → ℝ) (constantCoefficient : ℝ)
    (modes : Finset ℕ) (coefficient : ℕ → ℝ)
    (feature : ℕ → Code → ℝ)
    (hpositive : 0 < constantCoefficient)
    (hcoefficient : ∀ mode ∈ modes, 0 ≤ coefficient mode)
    (hcompatible : PaperExtension.node_n0017_compatible polynomial innerProducts)
    (hpointwise : ∀ x ∈ points, ∀ y ∈ points,
      polynomial (inner ℝ x y) = constantCoefficient +
        ∑ mode ∈ modes,
          coefficient mode * feature mode x * feature mode y)
    (first second : Code) (hfirst : first ∈ points)
    (hsecond : second ∈ points) (hdistinct : first ≠ second)
    (hnonzero : polynomial (inner ℝ first second) ≠ 0) :
    (points.card : ℝ) < polynomial 1 / constantCoefficient := by
  have hbound := linearProgramming_bound_for_spherical_code
    points hnonempty innerProducts hcode polynomial constantCoefficient
    modes coefficient feature hpositive hcoefficient hcompatible hpointwise
  rcases lt_or_eq_of_le hbound with hlt | heq
  · exact hlt
  · have hconditions := (spherical_code_LP_equality_iff_conditions
      points hnonempty innerProducts hcode polynomial constantCoefficient
      modes coefficient feature hpositive hcoefficient hcompatible hpointwise).mp heq
    exact False.elim (hnonzero
      (hconditions.1 first hfirst second hsecond hdistinct))

end PaperProgress


namespace PaperProgress

def IsFiniteFeatureDesign
    {Code : Type*} (points : Finset Code)
    (feature : ℕ → Code → ℝ) (strength : ℕ) : Prop :=
  ∀ mode, 0 < mode → mode ≤ strength →
    ∑ x ∈ points, feature mode x = 0

theorem design_cardinality_lower_bound
    {Code : Type*} [DecidableEq Code]
    (points : Finset Code) (hnonempty : points.Nonempty)
    (polynomial : ℝ → ℝ) (inner : Code → Code → ℝ)
    (constantCoefficient : ℝ) (hpositive : 0 < constantCoefficient)
    (modes : Finset ℕ) (coefficient : ℕ → ℝ)
    (feature : ℕ → Code → ℝ) (strength : ℕ)
    (hdesign : IsFiniteFeatureDesign points feature strength)
    (hmode : ∀ mode ∈ modes, 0 < mode)
    (hcoefficient : ∀ mode ∈ modes,
      strength < mode → coefficient mode ≤ 0)
    (hdiagonal : ∀ x ∈ points,
      polynomial (inner x x) = polynomial 1)
    (hoffDiagonal : ∀ x ∈ points, ∀ y ∈ points,
      x ≠ y → 0 ≤ polynomial (inner x y))
    (hpointwise : ∀ x ∈ points, ∀ y ∈ points,
      polynomial (inner x y) = constantCoefficient +
        ∑ mode ∈ modes,
          coefficient mode * feature mode x * feature mode y) :
    polynomial 1 / constantCoefficient ≤ (points.card : ℝ) := by
  have hmoment :
      ∑ mode ∈ modes,
        coefficient mode * (∑ x ∈ points, feature mode x) ^ 2 ≤ 0 := by
    apply Finset.sum_nonpos
    intro mode hmem
    by_cases hlow : mode ≤ strength
    · rw [hdesign mode (hmode mode hmem) hlow]
      simp
    · have hhigh : strength < mode := Nat.lt_of_not_ge hlow
      exact mul_nonpos_of_nonpos_of_nonneg
        (hcoefficient mode hmem hhigh) (sq_nonneg _)
  have hupper :
      (∑ x ∈ points, ∑ y ∈ points, polynomial (inner x y)) ≤
      constantCoefficient * (points.card : ℝ) ^ 2 := by
    rw [finite_feature_expansion_double_sum
      points modes polynomial inner constantCoefficient coefficient feature
      hpointwise]
    linarith
  have hrow (x : Code) (hx : x ∈ points) :
      polynomial 1 ≤ ∑ y ∈ points, polynomial (inner x y) := by
    calc
      polynomial 1 = ∑ y ∈ points,
          if x = y then polynomial 1 else 0 := by simp [hx]
      _ ≤ ∑ y ∈ points, polynomial (inner x y) := by
        apply Finset.sum_le_sum
        intro y hy
        by_cases hxy : x = y
        · subst y
          simp [hdiagonal x hx]
        · simpa [hxy] using hoffDiagonal x hx y hy hxy
  have hlower :
      (points.card : ℝ) * polynomial 1 ≤
      ∑ x ∈ points, ∑ y ∈ points, polynomial (inner x y) := by
    calc
      (points.card : ℝ) * polynomial 1 =
          ∑ x ∈ points, polynomial 1 := by simp
      _ ≤ ∑ x ∈ points, ∑ y ∈ points,
          polynomial (inner x y) := by
        apply Finset.sum_le_sum
        intro x hx
        exact hrow x hx
  have hcard : 0 < (points.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hnonempty
  have hkey :
      (points.card : ℝ) * polynomial 1 ≤
        constantCoefficient * (points.card : ℝ) ^ 2 :=
    le_trans hlower hupper
  have hsimple : polynomial 1 ≤
      constantCoefficient * (points.card : ℝ) := by
    nlinarith
  exact (div_le_iff₀ hpositive).2 (by nlinarith)

end PaperProgress


namespace PaperProgress

theorem annihilator_double_sum_eq_card
    {Code : Type*} [DecidableEq Code]
    (points : Finset Code) (inner : Code → Code → ℝ)
    (innerProducts : Finset ℝ) (polynomial : Polynomial ℝ)
    (hannihilator : Source_022.hf_n0032 innerProducts polynomial)
    (hdiagonal : ∀ x ∈ points, inner x x = 1)
    (hoffDiagonal : ∀ x ∈ points, ∀ y ∈ points,
      x ≠ y → inner x y ∈ innerProducts) :
    (∑ x ∈ points, ∑ y ∈ points,
      polynomial.eval (inner x y)) = (points.card : ℝ) := by
  have hrow (x : Code) (hx : x ∈ points) :
      (∑ y ∈ points, polynomial.eval (inner x y)) = 1 := by
    calc
      (∑ y ∈ points, polynomial.eval (inner x y)) =
          ∑ y ∈ points, if x = y then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro y hy
        by_cases hxy : x = y
        · subst y
          simp [hdiagonal x hx, hannihilator.1]
        · simp [hxy, hannihilator.2 (inner x y)
            (hoffDiagonal x hx y hy hxy)]
      _ = 1 := by simp [hx]
  calc
    (∑ x ∈ points, ∑ y ∈ points,
      polynomial.eval (inner x y)) =
        ∑ x ∈ points, (1 : ℝ) := by
      apply Finset.sum_congr rfl
      intro x hx
      exact hrow x hx
    _ = (points.card : ℝ) := by simp

theorem annihilator_feature_coefficient_identity
    {Code : Type*} [DecidableEq Code]
    (points : Finset Code) (inner : Code → Code → ℝ)
    (innerProducts : Finset ℝ) (polynomial : Polynomial ℝ)
    (constantCoefficient : ℝ)
    (modes : Finset ℕ) (coefficient : ℕ → ℝ)
    (feature : ℕ → Code → ℝ)
    (hannihilator : Source_022.hf_n0032 innerProducts polynomial)
    (hdiagonal : ∀ x ∈ points, inner x x = 1)
    (hoffDiagonal : ∀ x ∈ points, ∀ y ∈ points,
      x ≠ y → inner x y ∈ innerProducts)
    (hpointwise : ∀ x ∈ points, ∀ y ∈ points,
      polynomial.eval (inner x y) = constantCoefficient +
        ∑ mode ∈ modes,
          coefficient mode * feature mode x * feature mode y) :
    (points.card : ℝ) *
      (1 - constantCoefficient * (points.card : ℝ)) =
        ∑ mode ∈ modes,
          coefficient mode * (∑ x ∈ points, feature mode x) ^ 2 := by
  have hsum := annihilator_double_sum_eq_card
    points inner innerProducts polynomial hannihilator
    hdiagonal hoffDiagonal
  have hexpansion := finite_feature_expansion_double_sum
    points modes polynomial.eval inner constantCoefficient coefficient
    feature hpointwise
  rw [hsum] at hexpansion
  linarith [hexpansion]

end PaperProgress


namespace PaperProgress

theorem annihilator_positive_feature_bound
    {Code : Type*} [DecidableEq Code]
    (points : Finset Code) (hnonempty : points.Nonempty)
    (inner : Code → Code → ℝ)
    (innerProducts : Finset ℝ) (polynomial : Polynomial ℝ)
    (constantCoefficient : ℝ) (hpositive : 0 < constantCoefficient)
    (modes : Finset ℕ) (coefficient : ℕ → ℝ)
    (feature : ℕ → Code → ℝ)
    (hcoefficient : ∀ mode ∈ modes, 0 ≤ coefficient mode)
    (hannihilator : Source_022.hf_n0032 innerProducts polynomial)
    (hdiagonal : ∀ x ∈ points, inner x x = 1)
    (hoffDiagonal : ∀ x ∈ points, ∀ y ∈ points,
      x ≠ y → inner x y ∈ innerProducts)
    (hpointwise : ∀ x ∈ points, ∀ y ∈ points,
      polynomial.eval (inner x y) = constantCoefficient +
        ∑ mode ∈ modes,
          coefficient mode * feature mode x * feature mode y) :
    (points.card : ℝ) ≤ 1 / constantCoefficient := by
  have hidentity := annihilator_feature_coefficient_identity
    points inner innerProducts polynomial constantCoefficient
    modes coefficient feature hannihilator hdiagonal
    hoffDiagonal hpointwise
  have hsum :
      0 ≤ ∑ mode ∈ modes,
        coefficient mode * (∑ x ∈ points, feature mode x) ^ 2 := by
    apply Finset.sum_nonneg
    intro mode hmode
    exact mul_nonneg (hcoefficient mode hmode) (sq_nonneg _)
  rw [← hidentity] at hsum
  have hcard : 0 < (points.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hnonempty
  have hunit : 0 ≤ 1 - constantCoefficient * (points.card : ℝ) := by
    rw [mul_comm] at hsum
    exact nonneg_of_mul_nonneg_left hsum hcard
  exact (le_div_iff₀ hpositive).2 (by nlinarith)

end PaperProgress


namespace PaperProgress

theorem tight_annihilator_forces_feature_vanishing
    {Code : Type*} [DecidableEq Code]
    (points : Finset Code) (inner : Code → Code → ℝ)
    (innerProducts : Finset ℝ) (polynomial : Polynomial ℝ)
    (constantCoefficient : ℝ) (hpositive : 0 < constantCoefficient)
    (modes : Finset ℕ) (coefficient : ℕ → ℝ)
    (feature : ℕ → Code → ℝ)
    (hcoefficient : ∀ mode ∈ modes, 0 ≤ coefficient mode)
    (hannihilator : Source_022.hf_n0032 innerProducts polynomial)
    (hdiagonal : ∀ x ∈ points, inner x x = 1)
    (hoffDiagonal : ∀ x ∈ points, ∀ y ∈ points,
      x ≠ y → inner x y ∈ innerProducts)
    (hpointwise : ∀ x ∈ points, ∀ y ∈ points,
      polynomial.eval (inner x y) = constantCoefficient +
        ∑ mode ∈ modes,
          coefficient mode * feature mode x * feature mode y)
    (htight : (points.card : ℝ) = 1 / constantCoefficient)
    (mode : ℕ) (hmode : mode ∈ modes)
    (hmodePositive : 0 < coefficient mode) :
    (∑ x ∈ points, feature mode x) = 0 := by
  have hidentity := annihilator_feature_coefficient_identity
    points inner innerProducts polynomial constantCoefficient
    modes coefficient feature hannihilator hdiagonal
    hoffDiagonal hpointwise
  have hsumzero :
      (∑ k ∈ modes,
        coefficient k * (∑ x ∈ points, feature k x) ^ 2) = 0 := by
    rw [← hidentity, htight]
    field_simp [ne_of_gt hpositive]
    ring
  have hnonneg (k : ℕ) (hk : k ∈ modes) :
      0 ≤ coefficient k * (∑ x ∈ points, feature k x) ^ 2 :=
    mul_nonneg (hcoefficient k hk) (sq_nonneg _)
  have htermle :
      coefficient mode * (∑ x ∈ points, feature mode x) ^ 2 ≤
        ∑ k ∈ modes,
          coefficient k * (∑ x ∈ points, feature k x) ^ 2 := by
    exact Finset.single_le_sum (fun k hk => hnonneg k hk) hmode
  rw [hsumzero] at htermle
  have htermzero :
      coefficient mode * (∑ x ∈ points, feature mode x) ^ 2 = 0 :=
    le_antisymm htermle (hnonneg mode hmode)
  have hsquare := (mul_eq_zero.mp htermzero).resolve_left
    (ne_of_gt hmodePositive)
  nlinarith

end PaperProgress


namespace PaperProgress

theorem finite_feature_double_sum_zero_iff
    {Code : Type*} (points : Finset Code) (feature : Code → ℝ) :
    (∑ x ∈ points, ∑ y ∈ points,
      feature x * feature y) = 0 ↔
      (∑ x ∈ points, feature x) = 0 := by
  have hsum := weighted_feature_double_sum points 1 feature
  simp only [one_mul] at hsum
  rw [hsum]
  constructor
  · intro hzero
    nlinarith [sq_nonneg (∑ x ∈ points, feature x)]
  · intro hzero
    simp [hzero]

theorem finite_feature_design_iff_double_sums_zero
    {Code : Type*} (points : Finset Code)
    (feature : ℕ → Code → ℝ) (strength : ℕ) :
    IsFiniteFeatureDesign points feature strength ↔
      ∀ mode, 0 < mode → mode ≤ strength →
        (∑ x ∈ points, ∑ y ∈ points,
          feature mode x * feature mode y) = 0 := by
  constructor
  · intro hdesign mode hpositive hdegree
    exact (finite_feature_double_sum_zero_iff
      points (feature mode)).2 (hdesign mode hpositive hdegree)
  · intro hdouble mode hpositive hdegree
    exact (finite_feature_double_sum_zero_iff
      points (feature mode)).1 (hdouble mode hpositive hdegree)

end PaperProgress


namespace PaperProgress

theorem spherical_design_cardinality_lower_bound
    {Code : Type*} [NormedAddCommGroup Code]
    [InnerProductSpace ℝ Code] [DecidableEq Code]
    (points : Finset Code) (hnonempty : points.Nonempty)
    (innerProducts : Set ℝ)
    (hcode : Source_020.hf_n0016 Code innerProducts (points : Set Code))
    (polynomial : ℝ → ℝ) (constantCoefficient : ℝ)
    (hpositive : 0 < constantCoefficient)
    (modes : Finset ℕ) (coefficient : ℕ → ℝ)
    (feature : ℕ → Code → ℝ) (strength : ℕ)
    (hdesign : IsFiniteFeatureDesign points feature strength)
    (hmode : ∀ mode ∈ modes, 0 < mode)
    (hcoefficient : ∀ mode ∈ modes,
      strength < mode → coefficient mode ≤ 0)
    (hpolynomial : ∀ value ∈ Set.Icc (-1 : ℝ) 1,
      0 ≤ polynomial value)
    (hpointwise : ∀ x ∈ points, ∀ y ∈ points,
      polynomial (inner ℝ x y) = constantCoefficient +
        ∑ mode ∈ modes,
          coefficient mode * feature mode x * feature mode y) :
    polynomial 1 / constantCoefficient ≤ (points.card : ℝ) := by
  rcases hcode with ⟨_, hunit, _⟩
  apply design_cardinality_lower_bound points hnonempty
    polynomial (inner ℝ) constantCoefficient hpositive
    modes coefficient feature strength hdesign hmode hcoefficient
  · intro x hx
    have hnorm : ‖x‖ = 1 := hunit x (by simpa using hx)
    rw [real_inner_self_eq_norm_sq, hnorm]
    norm_num
  · intro x hx y hy hxy
    have hxunit : ‖x‖ = 1 := hunit x (by simpa using hx)
    have hyunit : ‖y‖ = 1 := hunit y (by simpa using hy)
    exact hpolynomial _
      (real_inner_mem_Icc_of_norm_eq_one hxunit hyunit)
  · exact hpointwise

end PaperProgress


namespace PaperProgress

theorem design_bound_equality_forces_conditions
    {Code : Type*} [DecidableEq Code]
    (points : Finset Code) (polynomial : ℝ → ℝ)
    (inner : Code → Code → ℝ) (constantCoefficient : ℝ)
    (hpositive : 0 < constantCoefficient)
    (modes : Finset ℕ) (coefficient : ℕ → ℝ)
    (feature : ℕ → Code → ℝ) (strength : ℕ)
    (hdesign : IsFiniteFeatureDesign points feature strength)
    (hmode : ∀ mode ∈ modes, 0 < mode)
    (hcoefficient : ∀ mode ∈ modes,
      strength < mode → coefficient mode ≤ 0)
    (hdiagonal : ∀ x ∈ points,
      polynomial (inner x x) = polynomial 1)
    (hoffDiagonal : ∀ x ∈ points, ∀ y ∈ points,
      x ≠ y → 0 ≤ polynomial (inner x y))
    (hpointwise : ∀ x ∈ points, ∀ y ∈ points,
      polynomial (inner x y) = constantCoefficient +
        ∑ mode ∈ modes,
          coefficient mode * feature mode x * feature mode y)
    (hequality : (points.card : ℝ) =
      polynomial 1 / constantCoefficient) :
    (∀ x ∈ points, ∀ y ∈ points,
      x ≠ y → polynomial (inner x y) = 0) ∧
    (∀ mode ∈ modes, strength < mode → coefficient mode < 0 →
      (∑ x ∈ points, feature mode x) = 0) := by
  have hlinear : (points.card : ℝ) * constantCoefficient = polynomial 1 :=
    (eq_div_iff (ne_of_gt hpositive)).mp hequality
  have hdiageq :
      constantCoefficient * (points.card : ℝ) ^ 2 =
        (points.card : ℝ) * polynomial 1 := by
    calc
      _ = (points.card : ℝ) *
            ((points.card : ℝ) * constantCoefficient) := by ring
      _ = (points.card : ℝ) * polynomial 1 := by rw [hlinear]
  have hterm (mode : ℕ) (hmem : mode ∈ modes) :
      coefficient mode * (∑ x ∈ points, feature mode x) ^ 2 ≤ 0 := by
    by_cases hlow : mode ≤ strength
    · rw [hdesign mode (hmode mode hmem) hlow]
      simp
    · exact mul_nonpos_of_nonpos_of_nonneg
        (hcoefficient mode hmem (Nat.lt_of_not_ge hlow))
        (sq_nonneg _)
  have hmoment :
      ∑ mode ∈ modes,
        coefficient mode * (∑ x ∈ points, feature mode x) ^ 2 ≤ 0 := by
    exact Finset.sum_nonpos (fun mode hmem => hterm mode hmem)
  have hexpansion := finite_feature_expansion_double_sum
    points modes polynomial inner constantCoefficient coefficient
    feature hpointwise
  have hupper :
      (∑ x ∈ points, ∑ y ∈ points, polynomial (inner x y)) ≤
        (points.card : ℝ) * polynomial 1 := by
    rw [hexpansion, hdiageq]
    linarith
  have hrow (x : Code) (hx : x ∈ points) :
      polynomial 1 ≤ ∑ y ∈ points, polynomial (inner x y) := by
    calc
      polynomial 1 = ∑ y ∈ points,
          if x = y then polynomial 1 else 0 := by simp [hx]
      _ ≤ ∑ y ∈ points, polynomial (inner x y) := by
        apply Finset.sum_le_sum
        intro y hy
        by_cases hxy : x = y
        · subst y
          simp [hdiagonal x hx]
        · simpa [hxy] using hoffDiagonal x hx y hy hxy
  have hlower :
      (points.card : ℝ) * polynomial 1 ≤
      ∑ x ∈ points, ∑ y ∈ points, polynomial (inner x y) := by
    calc
      (points.card : ℝ) * polynomial 1 =
          ∑ x ∈ points, polynomial 1 := by simp
      _ ≤ ∑ x ∈ points, ∑ y ∈ points,
          polynomial (inner x y) := by
        apply Finset.sum_le_sum
        intro x hx
        exact hrow x hx
  have htotal :
      (∑ x ∈ points, ∑ y ∈ points, polynomial (inner x y)) =
        (points.card : ℝ) * polynomial 1 :=
    le_antisymm hupper hlower
  have hmomentzero :
      (∑ mode ∈ modes,
        coefficient mode * (∑ x ∈ points, feature mode x) ^ 2) = 0 := by
    rw [htotal, hdiageq] at hexpansion
    linarith [hexpansion]
  have hdecomp :
      (∑ x ∈ points, ∑ y ∈ points, polynomial (inner x y)) =
        (points.card : ℝ) * polynomial 1 +
          (∑ x ∈ points, ∑ y ∈ points,
            if x = y then 0 else polynomial (inner x y)) := by
    calc
      _ = ∑ x ∈ points, ∑ y ∈ points,
            ((if x = y then polynomial 1 else 0) +
              (if x = y then 0 else polynomial (inner x y))) := by
        apply Finset.sum_congr rfl
        intro x hx
        apply Finset.sum_congr rfl
        intro y hy
        by_cases hxy : x = y
        · subst y
          simp [hdiagonal x hx]
        · simp [hxy]
      _ = (∑ x ∈ points, ∑ y ∈ points,
            if x = y then polynomial 1 else 0) +
          (∑ x ∈ points, ∑ y ∈ points,
            if x = y then 0 else polynomial (inner x y)) := by
              simp only [Finset.sum_add_distrib]
      _ = (points.card : ℝ) * polynomial 1 + _ := by
        congr 1
        simp
  have hoffzero :
      (∑ x ∈ points, ∑ y ∈ points,
        if x = y then 0 else polynomial (inner x y)) = 0 := by
    rw [htotal] at hdecomp
    linarith
  constructor
  · intro first hfirst second hsecond hdistinct
    have hnonneg (x : Code) (hx : x ∈ points)
        (y : Code) (hy : y ∈ points) :
        0 ≤ if x = y then 0 else polynomial (inner x y) := by
      by_cases hxy : x = y
      · simp [hxy]
      · simpa [hxy] using hoffDiagonal x hx y hy hxy
    have hrowzero (x : Code) (hx : x ∈ points) :
        (∑ y ∈ points,
          if x = y then 0 else polynomial (inner x y)) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun x hx => Finset.sum_nonneg
          (fun y hy => hnonneg x hx y hy))).mp hoffzero x hx
    have hentryzero :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun y hy => hnonneg first hfirst y hy)).mp
        (hrowzero first hfirst) second hsecond
    simpa [hdistinct] using hentryzero
  · intro mode hmem hhigh hnegative
    have htermzero :
        coefficient mode *
          (∑ x ∈ points, feature mode x) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonpos
        (fun k hk => hterm k hk)).mp hmomentzero mode hmem
    have hsquare : (∑ x ∈ points, feature mode x) ^ 2 = 0 :=
      (mul_eq_zero.mp htermzero).resolve_left (ne_of_lt hnegative)
    exact sq_eq_zero_iff.mp hsquare

end PaperProgress


namespace PaperProgress

theorem design_conditions_force_bound_equality
    {Code : Type*} [DecidableEq Code]
    (points : Finset Code) (hnonempty : points.Nonempty)
    (polynomial : ℝ → ℝ)
    (inner : Code → Code → ℝ) (constantCoefficient : ℝ)
    (hpositive : 0 < constantCoefficient)
    (modes : Finset ℕ) (coefficient : ℕ → ℝ)
    (feature : ℕ → Code → ℝ) (strength : ℕ)
    (hdesign : IsFiniteFeatureDesign points feature strength)
    (hmode : ∀ mode ∈ modes, 0 < mode)
    (hcoefficient : ∀ mode ∈ modes,
      strength < mode → coefficient mode ≤ 0)
    (hdiagonal : ∀ x ∈ points,
      polynomial (inner x x) = polynomial 1)
    (hpointwise : ∀ x ∈ points, ∀ y ∈ points,
      polynomial (inner x y) = constantCoefficient +
        ∑ mode ∈ modes,
          coefficient mode * feature mode x * feature mode y)
    (hoffzero : ∀ x ∈ points, ∀ y ∈ points,
      x ≠ y → polynomial (inner x y) = 0)
    (hmodeszero : ∀ mode ∈ modes,
      strength < mode → coefficient mode < 0 →
        (∑ x ∈ points, feature mode x) = 0) :
    (points.card : ℝ) = polynomial 1 / constantCoefficient := by
  have hmodezero (mode : ℕ) (hmem : mode ∈ modes) :
      coefficient mode * (∑ x ∈ points, feature mode x) ^ 2 = 0 := by
    by_cases hlow : mode ≤ strength
    · rw [hdesign mode (hmode mode hmem) hlow]
      simp
    · have hhigh : strength < mode := Nat.lt_of_not_ge hlow
      rcases lt_or_eq_of_le (hcoefficient mode hmem hhigh) with hneg | hzero
      · rw [hmodeszero mode hmem hhigh hneg]
        simp
      · rw [hzero]
        simp
  have hmomentzero :
      (∑ mode ∈ modes,
        coefficient mode * (∑ x ∈ points, feature mode x) ^ 2) = 0 := by
    apply Finset.sum_eq_zero
    intro mode hmem
    exact hmodezero mode hmem
  have hrow (x : Code) (hx : x ∈ points) :
      (∑ y ∈ points, polynomial (inner x y)) = polynomial 1 := by
    calc
      (∑ y ∈ points, polynomial (inner x y)) =
          ∑ y ∈ points, if x = y then polynomial 1 else 0 := by
        apply Finset.sum_congr rfl
        intro y hy
        by_cases hxy : x = y
        · subst y
          simp [hdiagonal x hx]
        · simp [hxy, hoffzero x hx y hy hxy]
      _ = polynomial 1 := by simp [hx]
  have htotal :
      (∑ x ∈ points, ∑ y ∈ points,
        polynomial (inner x y)) =
        (points.card : ℝ) * polynomial 1 := by
    calc
      _ = ∑ x ∈ points, polynomial 1 := by
        apply Finset.sum_congr rfl
        intro x hx
        exact hrow x hx
      _ = (points.card : ℝ) * polynomial 1 := by simp
  have hexpansion := finite_feature_expansion_double_sum
    points modes polynomial inner constantCoefficient coefficient
    feature hpointwise
  rw [htotal, hmomentzero, add_zero] at hexpansion
  have hcard : 0 < (points.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hnonempty
  have hproduct :
      (points.card : ℝ) * polynomial 1 =
      (points.card : ℝ) *
        (constantCoefficient * (points.card : ℝ)) := by
    nlinarith [hexpansion]
  have hlinear : polynomial 1 =
      constantCoefficient * (points.card : ℝ) :=
    mul_left_cancel₀ (ne_of_gt hcard) hproduct
  exact (eq_div_iff (ne_of_gt hpositive)).2 (by nlinarith)

end PaperProgress


namespace PaperProgress

theorem design_cardinality_equality_iff_conditions
    {Code : Type*} [DecidableEq Code]
    (points : Finset Code) (hnonempty : points.Nonempty)
    (polynomial : ℝ → ℝ)
    (inner : Code → Code → ℝ) (constantCoefficient : ℝ)
    (hpositive : 0 < constantCoefficient)
    (modes : Finset ℕ) (coefficient : ℕ → ℝ)
    (feature : ℕ → Code → ℝ) (strength : ℕ)
    (hdesign : IsFiniteFeatureDesign points feature strength)
    (hmode : ∀ mode ∈ modes, 0 < mode)
    (hcoefficient : ∀ mode ∈ modes,
      strength < mode → coefficient mode ≤ 0)
    (hdiagonal : ∀ x ∈ points,
      polynomial (inner x x) = polynomial 1)
    (hoffDiagonal : ∀ x ∈ points, ∀ y ∈ points,
      x ≠ y → 0 ≤ polynomial (inner x y))
    (hpointwise : ∀ x ∈ points, ∀ y ∈ points,
      polynomial (inner x y) = constantCoefficient +
        ∑ mode ∈ modes,
          coefficient mode * feature mode x * feature mode y) :
    (points.card : ℝ) = polynomial 1 / constantCoefficient ↔
      (∀ x ∈ points, ∀ y ∈ points,
        x ≠ y → polynomial (inner x y) = 0) ∧
      (∀ mode ∈ modes, strength < mode → coefficient mode < 0 →
        (∑ x ∈ points, feature mode x) = 0) := by
  constructor
  · intro hequality
    exact design_bound_equality_forces_conditions
      points polynomial inner constantCoefficient hpositive
      modes coefficient feature strength hdesign hmode hcoefficient
      hdiagonal hoffDiagonal hpointwise hequality
  · rintro ⟨hoffzero, hmodeszero⟩
    exact design_conditions_force_bound_equality
      points hnonempty polynomial inner constantCoefficient hpositive
      modes coefficient feature strength hdesign hmode hcoefficient
      hdiagonal hpointwise hoffzero hmodeszero

end PaperProgress


namespace PaperProgress

theorem spherical_design_cardinality_equality_iff_conditions
    {Code : Type*} [NormedAddCommGroup Code]
    [InnerProductSpace ℝ Code] [DecidableEq Code]
    (points : Finset Code) (hnonempty : points.Nonempty)
    (innerProducts : Set ℝ)
    (hcode : Source_020.hf_n0016 Code innerProducts (points : Set Code))
    (polynomial : ℝ → ℝ) (constantCoefficient : ℝ)
    (hpositive : 0 < constantCoefficient)
    (modes : Finset ℕ) (coefficient : ℕ → ℝ)
    (feature : ℕ → Code → ℝ) (strength : ℕ)
    (hdesign : IsFiniteFeatureDesign points feature strength)
    (hmode : ∀ mode ∈ modes, 0 < mode)
    (hcoefficient : ∀ mode ∈ modes,
      strength < mode → coefficient mode ≤ 0)
    (hpolynomial : ∀ value ∈ Set.Icc (-1 : ℝ) 1,
      0 ≤ polynomial value)
    (hpointwise : ∀ x ∈ points, ∀ y ∈ points,
      polynomial (inner ℝ x y) = constantCoefficient +
        ∑ mode ∈ modes,
          coefficient mode * feature mode x * feature mode y) :
    (points.card : ℝ) = polynomial 1 / constantCoefficient ↔
      (∀ x ∈ points, ∀ y ∈ points,
        x ≠ y → polynomial (inner ℝ x y) = 0) ∧
      (∀ mode ∈ modes, strength < mode → coefficient mode < 0 →
        (∑ x ∈ points, feature mode x) = 0) := by
  rcases hcode with ⟨_, hunit, _⟩
  apply design_cardinality_equality_iff_conditions
    points hnonempty polynomial (inner ℝ) constantCoefficient
    hpositive modes coefficient feature strength hdesign
    hmode hcoefficient
  · intro x hx
    have hnorm : ‖x‖ = 1 := hunit x (by simpa using hx)
    rw [real_inner_self_eq_norm_sq, hnorm]
    norm_num
  · intro x hx y hy hxy
    have hxunit : ‖x‖ = 1 := hunit x (by simpa using hx)
    have hyunit : ‖y‖ = 1 := hunit y (by simpa using hy)
    exact hpolynomial _
      (real_inner_mem_Icc_of_norm_eq_one hxunit hyunit)
  · exact hpointwise

end PaperProgress


namespace PaperProgress

def IsFiniteHarmonicFeatureDesign
    {Code Index : Type*} (points : Finset Code)
    (indices : ℕ → Finset Index)
    (feature : ℕ → Index → Code → ℝ)
    (strength : ℕ) : Prop :=
  ∀ mode, 0 < mode → mode ≤ strength →
    ∀ index ∈ indices mode,
      ∑ x ∈ points, feature mode index x = 0

theorem finite_feature_energy_zero_iff
    {Code Index : Type*} (points : Finset Code)
    (indices : Finset Index) (feature : Index → Code → ℝ) :
    (∑ index ∈ indices,
      (∑ x ∈ points, feature index x) ^ 2) = 0 ↔
      ∀ index ∈ indices,
        (∑ x ∈ points, feature index x) = 0 := by
  constructor
  · intro hzero index hindex
    have hsquare : (∑ x ∈ points, feature index x) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun j hj => sq_nonneg _)).mp hzero index hindex
    exact sq_eq_zero_iff.mp hsquare
  · intro hvanish
    apply Finset.sum_eq_zero
    intro index hindex
    rw [hvanish index hindex]
    simp

theorem finite_harmonic_design_iff_energy_zero
    {Code Index : Type*} (points : Finset Code)
    (indices : ℕ → Finset Index)
    (feature : ℕ → Index → Code → ℝ)
    (strength : ℕ) :
    IsFiniteHarmonicFeatureDesign points indices feature strength ↔
      ∀ mode, 0 < mode → mode ≤ strength →
        (∑ index ∈ indices mode,
          (∑ x ∈ points, feature mode index x) ^ 2) = 0 := by
  constructor
  · intro hdesign mode hpositive hstrength
    exact (finite_feature_energy_zero_iff
      points (indices mode) (feature mode)).2
      (hdesign mode hpositive hstrength)
  · intro henergy mode hpositive hstrength
    exact (finite_feature_energy_zero_iff
      points (indices mode) (feature mode)).1
      (henergy mode hpositive hstrength)

end PaperProgress


namespace PaperProgress

theorem indexed_feature_double_sum
    {Code Index : Type*} (points : Finset Code)
    (indices : Finset Index) (coefficient : ℝ)
    (feature : Index → Code → ℝ) :
    (∑ x ∈ points, ∑ y ∈ points, ∑ index ∈ indices,
      coefficient * feature index x * feature index y) =
      coefficient * ∑ index ∈ indices,
        (∑ x ∈ points, feature index x) ^ 2 := by
  calc
    (∑ x ∈ points, ∑ y ∈ points, ∑ index ∈ indices,
      coefficient * feature index x * feature index y) =
        ∑ x ∈ points, ∑ index ∈ indices, ∑ y ∈ points,
          coefficient * feature index x * feature index y := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.sum_comm]
    _ = ∑ index ∈ indices, ∑ x ∈ points, ∑ y ∈ points,
          coefficient * feature index x * feature index y := by
      rw [Finset.sum_comm]
    _ = ∑ index ∈ indices,
          coefficient * (∑ x ∈ points, feature index x) ^ 2 := by
      apply Finset.sum_congr rfl
      intro index hindex
      exact weighted_feature_double_sum
        points coefficient (feature index)
    _ = coefficient * ∑ index ∈ indices,
          (∑ x ∈ points, feature index x) ^ 2 := by
      rw [Finset.mul_sum]

theorem indexed_feature_expansion_double_sum
    {Code Index : Type*} (points : Finset Code)
    (modes : Finset ℕ) (indices : ℕ → Finset Index)
    (polynomial : ℝ → ℝ) (inner : Code → Code → ℝ)
    (constantCoefficient : ℝ) (coefficient : ℕ → ℝ)
    (feature : ℕ → Index → Code → ℝ)
    (hpointwise : ∀ x ∈ points, ∀ y ∈ points,
      polynomial (inner x y) = constantCoefficient +
        ∑ mode ∈ modes, coefficient mode *
          ∑ index ∈ indices mode,
            feature mode index x * feature mode index y) :
    (∑ x ∈ points, ∑ y ∈ points, polynomial (inner x y)) =
      constantCoefficient * (points.card : ℝ) ^ 2 +
        ∑ mode ∈ modes, coefficient mode *
          ∑ index ∈ indices mode,
            (∑ x ∈ points, feature mode index x) ^ 2 := by
  have hconstant :
      (∑ x ∈ points, ∑ y ∈ points, constantCoefficient) =
        constantCoefficient * (points.card : ℝ) ^ 2 := by
    simp
    ring
  calc
    (∑ x ∈ points, ∑ y ∈ points, polynomial (inner x y)) =
      ∑ x ∈ points, ∑ y ∈ points,
        (constantCoefficient +
          ∑ mode ∈ modes, coefficient mode *
            ∑ index ∈ indices mode,
              feature mode index x * feature mode index y) := by
      apply Finset.sum_congr rfl
      intro x hx
      apply Finset.sum_congr rfl
      intro y hy
      exact hpointwise x hx y hy
    _ = (∑ x ∈ points, ∑ y ∈ points, constantCoefficient) +
          (∑ x ∈ points, ∑ y ∈ points,
            ∑ mode ∈ modes, coefficient mode *
              ∑ index ∈ indices mode,
                feature mode index x * feature mode index y) := by
      simp only [Finset.sum_add_distrib]
    _ = constantCoefficient * (points.card : ℝ) ^ 2 +
          ∑ mode ∈ modes, coefficient mode *
            ∑ index ∈ indices mode,
              (∑ x ∈ points, feature mode index x) ^ 2 := by
      rw [hconstant]
      congr 1
      calc
        (∑ x ∈ points, ∑ y ∈ points,
          ∑ mode ∈ modes, coefficient mode *
            ∑ index ∈ indices mode,
              feature mode index x * feature mode index y) =
          ∑ x ∈ points, ∑ mode ∈ modes, ∑ y ∈ points,
            coefficient mode *
              ∑ index ∈ indices mode,
                feature mode index x * feature mode index y := by
          apply Finset.sum_congr rfl
          intro x hx
          rw [Finset.sum_comm]
        _ = ∑ mode ∈ modes, ∑ x ∈ points, ∑ y ∈ points,
              coefficient mode *
                ∑ index ∈ indices mode,
                  feature mode index x * feature mode index y := by
          rw [Finset.sum_comm]
        _ = ∑ mode ∈ modes, coefficient mode *
              ∑ index ∈ indices mode,
                (∑ x ∈ points, feature mode index x) ^ 2 := by
          apply Finset.sum_congr rfl
          intro mode hmode
          calc
            (∑ x ∈ points, ∑ y ∈ points,
              coefficient mode *
                ∑ index ∈ indices mode,
                  feature mode index x * feature mode index y) =
              ∑ x ∈ points, ∑ y ∈ points,
                ∑ index ∈ indices mode,
                  coefficient mode * feature mode index x *
                    feature mode index y := by
              apply Finset.sum_congr rfl
              intro x hx
              apply Finset.sum_congr rfl
              intro y hy
              simp only [Finset.mul_sum, mul_assoc]
            _ = coefficient mode *
                  ∑ index ∈ indices mode,
                    (∑ x ∈ points, feature mode index x) ^ 2 :=
              indexed_feature_double_sum
                points (indices mode) (coefficient mode) (feature mode)

end PaperProgress


namespace PaperProgress

theorem nonnegative_offDiagonal_total_ge_diagonal
    {Code : Type*} [DecidableEq Code]
    (points : Finset Code) (polynomial : ℝ → ℝ)
    (inner : Code → Code → ℝ)
    (hdiagonal : ∀ x ∈ points,
      polynomial (inner x x) = polynomial 1)
    (hoffDiagonal : ∀ x ∈ points, ∀ y ∈ points,
      x ≠ y → 0 ≤ polynomial (inner x y)) :
    (points.card : ℝ) * polynomial 1 ≤
      ∑ x ∈ points, ∑ y ∈ points,
        polynomial (inner x y) := by
  have hrow (x : Code) (hx : x ∈ points) :
      polynomial 1 ≤ ∑ y ∈ points,
        polynomial (inner x y) := by
    calc
      polynomial 1 = ∑ y ∈ points,
          if x = y then polynomial 1 else 0 := by simp [hx]
      _ ≤ ∑ y ∈ points, polynomial (inner x y) := by
        apply Finset.sum_le_sum
        intro y hy
        by_cases hxy : x = y
        · subst y
          simp [hdiagonal x hx]
        · simpa [hxy] using hoffDiagonal x hx y hy hxy
  calc
    (points.card : ℝ) * polynomial 1 =
        ∑ x ∈ points, polynomial 1 := by simp
    _ ≤ ∑ x ∈ points, ∑ y ∈ points,
        polynomial (inner x y) := by
      apply Finset.sum_le_sum
      intro x hx
      exact hrow x hx

theorem indexed_design_cardinality_lower_bound
    {Code Index : Type*} [DecidableEq Code]
    (points : Finset Code) (hnonempty : points.Nonempty)
    (polynomial : ℝ → ℝ) (inner : Code → Code → ℝ)
    (constantCoefficient : ℝ) (hpositive : 0 < constantCoefficient)
    (modes : Finset ℕ) (indices : ℕ → Finset Index)
    (coefficient : ℕ → ℝ) (feature : ℕ → Index → Code → ℝ)
    (strength : ℕ)
    (hdesign : IsFiniteHarmonicFeatureDesign
      points indices feature strength)
    (hmode : ∀ mode ∈ modes, 0 < mode)
    (hcoefficient : ∀ mode ∈ modes,
      strength < mode → coefficient mode ≤ 0)
    (hdiagonal : ∀ x ∈ points,
      polynomial (inner x x) = polynomial 1)
    (hoffDiagonal : ∀ x ∈ points, ∀ y ∈ points,
      x ≠ y → 0 ≤ polynomial (inner x y))
    (hpointwise : ∀ x ∈ points, ∀ y ∈ points,
      polynomial (inner x y) = constantCoefficient +
        ∑ mode ∈ modes, coefficient mode *
          ∑ index ∈ indices mode,
            feature mode index x * feature mode index y) :
    polynomial 1 / constantCoefficient ≤ (points.card : ℝ) := by
  have hmoment :
      ∑ mode ∈ modes, coefficient mode *
        ∑ index ∈ indices mode,
          (∑ x ∈ points, feature mode index x) ^ 2 ≤ 0 := by
    apply Finset.sum_nonpos
    intro mode hmem
    by_cases hlow : mode ≤ strength
    · have hzero :
          (∑ index ∈ indices mode,
            (∑ x ∈ points, feature mode index x) ^ 2) = 0 := by
        apply Finset.sum_eq_zero
        intro index hindex
        rw [hdesign mode (hmode mode hmem) hlow index hindex]
        simp
      rw [hzero]
      simp
    · have henergy :
          0 ≤ ∑ index ∈ indices mode,
            (∑ x ∈ points, feature mode index x) ^ 2 := by
        apply Finset.sum_nonneg
        intro index hindex
        exact sq_nonneg _
      exact mul_nonpos_of_nonpos_of_nonneg
        (hcoefficient mode hmem (Nat.lt_of_not_ge hlow)) henergy
  have hexpansion := indexed_feature_expansion_double_sum
    points modes indices polynomial inner constantCoefficient
    coefficient feature hpointwise
  have hupper :
      (∑ x ∈ points, ∑ y ∈ points, polynomial (inner x y)) ≤
        constantCoefficient * (points.card : ℝ) ^ 2 := by
    rw [hexpansion]
    linarith
  have hlower := nonnegative_offDiagonal_total_ge_diagonal
    points polynomial inner hdiagonal hoffDiagonal
  have hcard : 0 < (points.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hnonempty
  have hkey :
      (points.card : ℝ) * polynomial 1 ≤
        constantCoefficient * (points.card : ℝ) ^ 2 :=
    le_trans hlower hupper
  have hsimple : polynomial 1 ≤
      constantCoefficient * (points.card : ℝ) := by
    nlinarith
  exact (div_le_iff₀ hpositive).2 (by nlinarith)

end PaperProgress


namespace PaperProgress

theorem indexed_linearProgramming_cardinality_bound
    {Code Index : Type*} [DecidableEq Code]
    (points : Finset Code) (hnonempty : points.Nonempty)
    (polynomial : ℝ → ℝ) (innerProducts : Set ℝ)
    (inner : Code → Code → ℝ)
    (constantCoefficient : ℝ) (hpositive : 0 < constantCoefficient)
    (modes : Finset ℕ) (indices : ℕ → Finset Index)
    (coefficient : ℕ → ℝ) (feature : ℕ → Index → Code → ℝ)
    (hcoefficient : ∀ mode ∈ modes, 0 ≤ coefficient mode)
    (hcompatible : PaperExtension.node_n0017_compatible
      polynomial innerProducts)
    (hinner : ∀ x ∈ points, ∀ y ∈ points,
      x ≠ y → inner x y ∈ innerProducts)
    (hdiagonal : ∀ x ∈ points,
      polynomial (inner x x) = polynomial 1)
    (hpointwise : ∀ x ∈ points, ∀ y ∈ points,
      polynomial (inner x y) = constantCoefficient +
        ∑ mode ∈ modes, coefficient mode *
          ∑ index ∈ indices mode,
            feature mode index x * feature mode index y) :
    (points.card : ℝ) ≤ polynomial 1 / constantCoefficient := by
  apply linearProgramming_cardinality_bound points hnonempty
    polynomial innerProducts inner constantCoefficient
    hpositive hcompatible hinner hdiagonal
  rw [indexed_feature_expansion_double_sum
    points modes indices polynomial inner constantCoefficient
    coefficient feature hpointwise]
  have hmoment :
      0 ≤ ∑ mode ∈ modes, coefficient mode *
        ∑ index ∈ indices mode,
          (∑ x ∈ points, feature mode index x) ^ 2 := by
    apply Finset.sum_nonneg
    intro mode hmem
    apply mul_nonneg (hcoefficient mode hmem)
    apply Finset.sum_nonneg
    intro index hindex
    exact sq_nonneg _
  linarith

theorem indexed_spherical_design_cardinality_lower_bound
    {Code Index : Type*} [NormedAddCommGroup Code]
    [InnerProductSpace ℝ Code] [DecidableEq Code]
    (points : Finset Code) (hnonempty : points.Nonempty)
    (innerProducts : Set ℝ)
    (hcode : Source_020.hf_n0016 Code innerProducts (points : Set Code))
    (polynomial : ℝ → ℝ)
    (constantCoefficient : ℝ) (hpositive : 0 < constantCoefficient)
    (modes : Finset ℕ) (indices : ℕ → Finset Index)
    (coefficient : ℕ → ℝ) (feature : ℕ → Index → Code → ℝ)
    (strength : ℕ)
    (hdesign : IsFiniteHarmonicFeatureDesign
      points indices feature strength)
    (hmode : ∀ mode ∈ modes, 0 < mode)
    (hcoefficient : ∀ mode ∈ modes,
      strength < mode → coefficient mode ≤ 0)
    (hpolynomial : ∀ value ∈ Set.Icc (-1 : ℝ) 1,
      0 ≤ polynomial value)
    (hpointwise : ∀ x ∈ points, ∀ y ∈ points,
      polynomial (inner ℝ x y) = constantCoefficient +
        ∑ mode ∈ modes, coefficient mode *
          ∑ index ∈ indices mode,
            feature mode index x * feature mode index y) :
    polynomial 1 / constantCoefficient ≤ (points.card : ℝ) := by
  rcases hcode with ⟨_, hunit, _⟩
  apply indexed_design_cardinality_lower_bound
    points hnonempty polynomial (inner ℝ) constantCoefficient
    hpositive modes indices coefficient feature strength
    hdesign hmode hcoefficient
  · intro x hx
    have hnorm : ‖x‖ = 1 := hunit x (by simpa using hx)
    rw [real_inner_self_eq_norm_sq, hnorm]
    norm_num
  · intro x hx y hy hxy
    have hxunit : ‖x‖ = 1 := hunit x (by simpa using hx)
    have hyunit : ‖y‖ = 1 := hunit y (by simpa using hy)
    exact hpolynomial _
      (real_inner_mem_Icc_of_norm_eq_one hxunit hyunit)
  · exact hpointwise

end PaperProgress


namespace PaperProgress

theorem indexed_LP_equality_forces_conditions
    {Code Index : Type*} [DecidableEq Code]
    (points : Finset Code) (polynomial : ℝ → ℝ)
    (innerProducts : Set ℝ) (inner : Code → Code → ℝ)
    (constantCoefficient : ℝ) (hpositive : 0 < constantCoefficient)
    (modes : Finset ℕ) (indices : ℕ → Finset Index)
    (coefficient : ℕ → ℝ) (feature : ℕ → Index → Code → ℝ)
    (hcoefficient : ∀ mode ∈ modes, 0 ≤ coefficient mode)
    (hcompatible : PaperExtension.node_n0017_compatible
      polynomial innerProducts)
    (hinner : ∀ x ∈ points, ∀ y ∈ points,
      x ≠ y → inner x y ∈ innerProducts)
    (hdiagonal : ∀ x ∈ points,
      polynomial (inner x x) = polynomial 1)
    (hpointwise : ∀ x ∈ points, ∀ y ∈ points,
      polynomial (inner x y) = constantCoefficient +
        ∑ mode ∈ modes, coefficient mode *
          ∑ index ∈ indices mode,
            feature mode index x * feature mode index y)
    (hequality : (points.card : ℝ) =
      polynomial 1 / constantCoefficient) :
    (∀ x ∈ points, ∀ y ∈ points,
      x ≠ y → polynomial (inner x y) = 0) ∧
    (∀ mode ∈ modes, 0 < coefficient mode →
      ∀ index ∈ indices mode,
        (∑ x ∈ points, feature mode index x) = 0) := by
  have hnonneg (mode : ℕ) (hmode : mode ∈ modes) :
      0 ≤ coefficient mode *
        ∑ index ∈ indices mode,
          (∑ x ∈ points, feature mode index x) ^ 2 := by
    apply mul_nonneg (hcoefficient mode hmode)
    apply Finset.sum_nonneg
    intro index hindex
    exact sq_nonneg _
  have hmoment :
      0 ≤ ∑ mode ∈ modes, coefficient mode *
        ∑ index ∈ indices mode,
          (∑ x ∈ points, feature mode index x) ^ 2 :=
    Finset.sum_nonneg (fun mode hmode => hnonneg mode hmode)
  have hexpansion := indexed_feature_expansion_double_sum
    points modes indices polynomial inner constantCoefficient
    coefficient feature hpointwise
  have hlower :
      constantCoefficient * (points.card : ℝ) ^ 2 ≤
        ∑ x ∈ points, ∑ y ∈ points, polynomial (inner x y) := by
    rw [hexpansion]
    linarith
  have hlinear : (points.card : ℝ) * constantCoefficient = polynomial 1 :=
    (eq_div_iff (ne_of_gt hpositive)).mp hequality
  have hdiageq :
      constantCoefficient * (points.card : ℝ) ^ 2 =
        (points.card : ℝ) * polynomial 1 := by
    calc
      _ = (points.card : ℝ) *
            ((points.card : ℝ) * constantCoefficient) := by ring
      _ = (points.card : ℝ) * polynomial 1 := by rw [hlinear]
  have hupper := compatible_total_sum_le_diagonal
    points polynomial innerProducts inner hcompatible hinner hdiagonal
  rw [hexpansion, hdiageq] at hupper
  have hmomentzero :
      (∑ mode ∈ modes, coefficient mode *
        ∑ index ∈ indices mode,
          (∑ x ∈ points, feature mode index x) ^ 2) = 0 := by
    linarith
  constructor
  · intro first hfirst second hsecond hdistinct
    exact linearProgramming_equality_forces_offDiagonal_zero
      points polynomial innerProducts inner constantCoefficient
      hpositive hcompatible hinner hdiagonal hlower hequality
      first hfirst second hsecond hdistinct
  · intro mode hmode hmodePositive index hindex
    have htermzero :
        coefficient mode *
          ∑ index ∈ indices mode,
            (∑ x ∈ points, feature mode index x) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun k hk => hnonneg k hk)).mp hmomentzero mode hmode
    have henergyzero :
        (∑ index ∈ indices mode,
          (∑ x ∈ points, feature mode index x) ^ 2) = 0 :=
      (mul_eq_zero.mp htermzero).resolve_left (ne_of_gt hmodePositive)
    exact (finite_feature_energy_zero_iff
      points (indices mode) (feature mode)).1 henergyzero index hindex

end PaperProgress


namespace PaperProgress

theorem indexed_LP_conditions_force_equality
    {Code Index : Type*} [DecidableEq Code]
    (points : Finset Code) (hnonempty : points.Nonempty)
    (polynomial : ℝ → ℝ) (inner : Code → Code → ℝ)
    (constantCoefficient : ℝ) (hpositive : 0 < constantCoefficient)
    (modes : Finset ℕ) (indices : ℕ → Finset Index)
    (coefficient : ℕ → ℝ) (feature : ℕ → Index → Code → ℝ)
    (hcoefficient : ∀ mode ∈ modes, 0 ≤ coefficient mode)
    (hdiagonal : ∀ x ∈ points,
      polynomial (inner x x) = polynomial 1)
    (hpointwise : ∀ x ∈ points, ∀ y ∈ points,
      polynomial (inner x y) = constantCoefficient +
        ∑ mode ∈ modes, coefficient mode *
          ∑ index ∈ indices mode,
            feature mode index x * feature mode index y)
    (hoffzero : ∀ x ∈ points, ∀ y ∈ points,
      x ≠ y → polynomial (inner x y) = 0)
    (hmodeszero : ∀ mode ∈ modes, 0 < coefficient mode →
      ∀ index ∈ indices mode,
        (∑ x ∈ points, feature mode index x) = 0) :
    (points.card : ℝ) = polynomial 1 / constantCoefficient := by
  have htermzero (mode : ℕ) (hmode : mode ∈ modes) :
      coefficient mode *
        ∑ index ∈ indices mode,
          (∑ x ∈ points, feature mode index x) ^ 2 = 0 := by
    rcases eq_or_lt_of_le (hcoefficient mode hmode) with hzero | hpositiveMode
    · rw [← hzero]
      simp
    · have henergyzero :
          (∑ index ∈ indices mode,
            (∑ x ∈ points, feature mode index x) ^ 2) = 0 := by
        apply (finite_feature_energy_zero_iff
          points (indices mode) (feature mode)).2
        exact hmodeszero mode hmode hpositiveMode
      rw [henergyzero]
      simp
  have hmomentzero :
      (∑ mode ∈ modes, coefficient mode *
        ∑ index ∈ indices mode,
          (∑ x ∈ points, feature mode index x) ^ 2) = 0 := by
    apply Finset.sum_eq_zero
    intro mode hmode
    exact htermzero mode hmode
  have hrow (x : Code) (hx : x ∈ points) :
      (∑ y ∈ points, polynomial (inner x y)) = polynomial 1 := by
    calc
      (∑ y ∈ points, polynomial (inner x y)) =
          ∑ y ∈ points, if x = y then polynomial 1 else 0 := by
        apply Finset.sum_congr rfl
        intro y hy
        by_cases hxy : x = y
        · subst y
          simp [hdiagonal x hx]
        · simp [hxy, hoffzero x hx y hy hxy]
      _ = polynomial 1 := by simp [hx]
  have htotal :
      (∑ x ∈ points, ∑ y ∈ points,
        polynomial (inner x y)) =
        (points.card : ℝ) * polynomial 1 := by
    calc
      _ = ∑ x ∈ points, polynomial 1 := by
        apply Finset.sum_congr rfl
        intro x hx
        exact hrow x hx
      _ = (points.card : ℝ) * polynomial 1 := by simp
  have hexpansion := indexed_feature_expansion_double_sum
    points modes indices polynomial inner constantCoefficient
    coefficient feature hpointwise
  rw [htotal, hmomentzero, add_zero] at hexpansion
  have hcard : 0 < (points.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hnonempty
  have hproduct :
      (points.card : ℝ) * polynomial 1 =
      (points.card : ℝ) *
        (constantCoefficient * (points.card : ℝ)) := by
    nlinarith [hexpansion]
  have hlinear : polynomial 1 =
      constantCoefficient * (points.card : ℝ) :=
    mul_left_cancel₀ (ne_of_gt hcard) hproduct
  exact (eq_div_iff (ne_of_gt hpositive)).2 (by nlinarith)

end PaperProgress


namespace PaperProgress

theorem indexed_LP_equality_iff_conditions
    {Code Index : Type*} [DecidableEq Code]
    (points : Finset Code) (hnonempty : points.Nonempty)
    (polynomial : ℝ → ℝ) (innerProducts : Set ℝ)
    (inner : Code → Code → ℝ)
    (constantCoefficient : ℝ) (hpositive : 0 < constantCoefficient)
    (modes : Finset ℕ) (indices : ℕ → Finset Index)
    (coefficient : ℕ → ℝ) (feature : ℕ → Index → Code → ℝ)
    (hcoefficient : ∀ mode ∈ modes, 0 ≤ coefficient mode)
    (hcompatible : PaperExtension.node_n0017_compatible
      polynomial innerProducts)
    (hinner : ∀ x ∈ points, ∀ y ∈ points,
      x ≠ y → inner x y ∈ innerProducts)
    (hdiagonal : ∀ x ∈ points,
      polynomial (inner x x) = polynomial 1)
    (hpointwise : ∀ x ∈ points, ∀ y ∈ points,
      polynomial (inner x y) = constantCoefficient +
        ∑ mode ∈ modes, coefficient mode *
          ∑ index ∈ indices mode,
            feature mode index x * feature mode index y) :
    (points.card : ℝ) = polynomial 1 / constantCoefficient ↔
      (∀ x ∈ points, ∀ y ∈ points,
        x ≠ y → polynomial (inner x y) = 0) ∧
      (∀ mode ∈ modes, 0 < coefficient mode →
        ∀ index ∈ indices mode,
          (∑ x ∈ points, feature mode index x) = 0) := by
  constructor
  · intro hequality
    exact indexed_LP_equality_forces_conditions
      points polynomial innerProducts inner constantCoefficient
      hpositive modes indices coefficient feature hcoefficient
      hcompatible hinner hdiagonal hpointwise hequality
  · rintro ⟨hoffzero, hmodeszero⟩
    exact indexed_LP_conditions_force_equality
      points hnonempty polynomial inner constantCoefficient
      hpositive modes indices coefficient feature hcoefficient
      hdiagonal hpointwise hoffzero hmodeszero

theorem indexed_LP_bound_for_spherical_code
    {Code Index : Type*} [NormedAddCommGroup Code]
    [InnerProductSpace ℝ Code] [DecidableEq Code]
    (points : Finset Code) (hnonempty : points.Nonempty)
    (innerProducts : Set ℝ)
    (hcode : Source_020.hf_n0016 Code innerProducts (points : Set Code))
    (polynomial : ℝ → ℝ) (constantCoefficient : ℝ)
    (hpositive : 0 < constantCoefficient)
    (modes : Finset ℕ) (indices : ℕ → Finset Index)
    (coefficient : ℕ → ℝ) (feature : ℕ → Index → Code → ℝ)
    (hcoefficient : ∀ mode ∈ modes, 0 ≤ coefficient mode)
    (hcompatible : PaperExtension.node_n0017_compatible
      polynomial innerProducts)
    (hpointwise : ∀ x ∈ points, ∀ y ∈ points,
      polynomial (inner ℝ x y) = constantCoefficient +
        ∑ mode ∈ modes, coefficient mode *
          ∑ index ∈ indices mode,
            feature mode index x * feature mode index y) :
    (points.card : ℝ) ≤ polynomial 1 / constantCoefficient := by
  rcases hcode with ⟨_, hunit, hinner⟩
  apply indexed_linearProgramming_cardinality_bound
    points hnonempty polynomial innerProducts (inner ℝ)
    constantCoefficient hpositive modes indices coefficient
    feature hcoefficient hcompatible
  · intro x hx y hy hxy
    exact hinner x (by simpa using hx) y (by simpa using hy) hxy
  · intro x hx
    have hnorm : ‖x‖ = 1 := hunit x (by simpa using hx)
    rw [real_inner_self_eq_norm_sq, hnorm]
    norm_num
  · exact hpointwise

end PaperProgress


namespace PaperProgress

theorem indexed_spherical_LP_equality_iff_conditions
    {Code Index : Type*} [NormedAddCommGroup Code]
    [InnerProductSpace ℝ Code] [DecidableEq Code]
    (points : Finset Code) (hnonempty : points.Nonempty)
    (innerProducts : Set ℝ)
    (hcode : Source_020.hf_n0016 Code innerProducts (points : Set Code))
    (polynomial : ℝ → ℝ) (constantCoefficient : ℝ)
    (hpositive : 0 < constantCoefficient)
    (modes : Finset ℕ) (indices : ℕ → Finset Index)
    (coefficient : ℕ → ℝ) (feature : ℕ → Index → Code → ℝ)
    (hcoefficient : ∀ mode ∈ modes, 0 ≤ coefficient mode)
    (hcompatible : PaperExtension.node_n0017_compatible
      polynomial innerProducts)
    (hpointwise : ∀ x ∈ points, ∀ y ∈ points,
      polynomial (inner ℝ x y) = constantCoefficient +
        ∑ mode ∈ modes, coefficient mode *
          ∑ index ∈ indices mode,
            feature mode index x * feature mode index y) :
    (points.card : ℝ) = polynomial 1 / constantCoefficient ↔
      (∀ x ∈ points, ∀ y ∈ points,
        x ≠ y → polynomial (inner ℝ x y) = 0) ∧
      (∀ mode ∈ modes, 0 < coefficient mode →
        ∀ index ∈ indices mode,
          (∑ x ∈ points, feature mode index x) = 0) := by
  rcases hcode with ⟨_, hunit, hinner⟩
  apply indexed_LP_equality_iff_conditions
    points hnonempty polynomial innerProducts (inner ℝ)
    constantCoefficient hpositive modes indices coefficient
    feature hcoefficient hcompatible
  · intro x hx y hy hxy
    exact hinner x (by simpa using hx) y (by simpa using hy) hxy
  · intro x hx
    have hnorm : ‖x‖ = 1 := hunit x (by simpa using hx)
    rw [real_inner_self_eq_norm_sq, hnorm]
    norm_num
  · exact hpointwise

end PaperProgress
