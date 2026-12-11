import Mathlib

namespace Source_008

def hf_n0070 (R : Type) [CommRing R] (g : ℕ → R) : PowerSeries R :=
  PowerSeries.mk fun n => if n = 0 then 0 else (-1 : R)^n * g n

end Source_008

namespace Source_009

def hf_n0086
        (DMStacks : Type)
        (StacksWithCStarAction : Type)
        (homotopyQuotientByCStar : StacksWithCStarAction → DMStacks)
        (chow : ℤ → DMStacks → Type) :
        ℤ → StacksWithCStarAction → Type :=
  fun i X => chow i (homotopyQuotientByCStar X)

end Source_009

namespace Source_011

def hf_n0044 {Cone Class : Type} (Dvir : Cone) (refinedZeroSectionIntersection : Cone → Class) : Class := (
  refinedZeroSectionIntersection Dvir
)

end Source_011

namespace PaperExtension

def node_n0002_virtualContribution
    {Class : Type*} (integrate : Class → ℚ)
    (intersection : Class → Class → Class)
    (virtualClass topChernClass : Class) : ℚ :=
  integrate (intersection virtualClass topChernClass)

end PaperExtension

namespace PaperProgress

theorem virtualSeries_constant_coefficient
    {R : Type} [CommRing R] (g : ℕ → R) :
    PowerSeries.coeff 0 (Source_008.hf_n0070 R g) = 0 := by
  simp [Source_008.hf_n0070]

theorem virtualSeries_coefficient
    {R : Type} [CommRing R] (g : ℕ → R)
    (n : ℕ) (hn : n ≠ 0) :
    PowerSeries.coeff n (Source_008.hf_n0070 R g) =
      (-1 : R) ^ n * g n := by
  simp [Source_008.hf_n0070, hn]

end PaperProgress

namespace PaperProgress

theorem virtualSeries_linear_coefficient
    {R : Type} [CommRing R] (g : ℕ → R) :
    PowerSeries.coeff 1 (Source_008.hf_n0070 R g) = -g 1 := by
  simp [Source_008.hf_n0070]

end PaperProgress

namespace PaperProgress

noncomputable def virtualSeriesTail
    (R : Type) [CommRing R] (coefficients : ℕ → R) : PowerSeries R :=
  PowerSeries.mk fun n => (-1 : R) ^ (n + 1) * coefficients (n + 1)

theorem virtualSeries_factor_X
    (R : Type) [CommRing R] (coefficients : ℕ → R) :
    Source_008.hf_n0070 R coefficients =
      PowerSeries.X * virtualSeriesTail R coefficients := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
      simp [Source_008.hf_n0070, PowerSeries.coeff_zero_X_mul]
  | succ n =>
      simp [Source_008.hf_n0070, virtualSeriesTail,
        PowerSeries.coeff_succ_X_mul]

end PaperProgress

namespace PaperProgress

theorem virtualSeries_add
    (R : Type) [CommRing R] (first second : ℕ → R) :
    Source_008.hf_n0070 R (fun n => first n + second n) =
      Source_008.hf_n0070 R first + Source_008.hf_n0070 R second := by
  apply PowerSeries.ext
  intro n
  by_cases hn : n = 0
  · subst n
    simp [Source_008.hf_n0070]
  · simp [Source_008.hf_n0070, hn, mul_add]

end PaperProgress


namespace PaperProgress

theorem virtualSeries_sub
    (R : Type) [CommRing R] (first second : ℕ → R) :
    Source_008.hf_n0070 R (fun n => first n - second n) =
      Source_008.hf_n0070 R first - Source_008.hf_n0070 R second := by
  apply PowerSeries.ext
  intro n
  by_cases hn : n = 0
  · subst n
    simp [Source_008.hf_n0070]
  · simp [Source_008.hf_n0070, hn, mul_sub]

theorem virtualSeries_neg
    (R : Type) [CommRing R] (coefficients : ℕ → R) :
    Source_008.hf_n0070 R (fun n => -coefficients n) =
      -Source_008.hf_n0070 R coefficients := by
  apply PowerSeries.ext
  intro n
  by_cases hn : n = 0
  · subst n
    simp [Source_008.hf_n0070]
  · simp [Source_008.hf_n0070, hn]

end PaperProgress
