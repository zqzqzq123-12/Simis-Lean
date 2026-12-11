import Mathlib

namespace NoetherCharge

variable {Form Variation : Type*}
variable [AddCommGroup Form]

def symplecticCurrent
    (deltaTheta : Variation → Variation → Form)
    (first second : Variation) : Form :=
  deltaTheta second first - deltaTheta first second

theorem symplecticCurrent_antisymm
    (deltaTheta : Variation → Variation → Form)
    (first second : Variation) :
    symplecticCurrent deltaTheta first second =
      -symplecticCurrent deltaTheta second first := by
  unfold symplecticCurrent
  abel

theorem exact_current_shift
    (d : Form →+ Form) (current contraction potential : Form) :
    current + d contraction + d potential =
      current + d (contraction + potential) := by
  rw [map_add]
  abel

end NoetherCharge

namespace PaperExtension

noncomputable def node_n0088_horizonEntropy
    (integratedCharge : ℝ) : ℝ :=
  2 * Real.pi * integratedCharge

end PaperExtension

namespace NoetherCharge

theorem symplecticCurrent_vanishes_of_symmetric
    {Form Variation : Type*} [AddCommGroup Form]
    (deltaTheta : Variation → Variation → Form)
    (first second : Variation)
    (hsymmetric : deltaTheta second first = deltaTheta first second) :
    symplecticCurrent deltaTheta first second = 0 := by
  simp [symplecticCurrent, hsymmetric]

end NoetherCharge

namespace NoetherCharge

theorem symplecticCurrent_add_left
    {Form Variation : Type*}
    [AddCommGroup Form] [AddCommGroup Variation]
    (deltaTheta : Variation → Variation → Form)
    (haddFirst : ∀ first second other,
      deltaTheta (first + second) other =
        deltaTheta first other + deltaTheta second other)
    (haddSecond : ∀ first second other,
      deltaTheta other (first + second) =
        deltaTheta other first + deltaTheta other second)
    (first second other : Variation) :
    symplecticCurrent deltaTheta (first + second) other =
      symplecticCurrent deltaTheta first other +
        symplecticCurrent deltaTheta second other := by
  unfold symplecticCurrent
  rw [haddFirst, haddSecond]
  abel

end NoetherCharge

namespace NoetherCharge

theorem symplecticCurrent_add_right
    {Form Variation : Type*}
    [AddCommGroup Form] [AddCommGroup Variation]
    (deltaTheta : Variation → Variation → Form)
    (haddFirst : ∀ first second other,
      deltaTheta (first + second) other =
        deltaTheta first other + deltaTheta second other)
    (haddSecond : ∀ first second other,
      deltaTheta other (first + second) =
        deltaTheta other first + deltaTheta other second)
    (first second other : Variation) :
    symplecticCurrent deltaTheta other (first + second) =
      symplecticCurrent deltaTheta other first +
        symplecticCurrent deltaTheta other second := by
  unfold symplecticCurrent
  rw [haddFirst, haddSecond]
  abel

end NoetherCharge

namespace NoetherCharge

theorem symplecticCurrent_self_zero
    {Form Variation : Type*} [AddCommGroup Form]
    (deltaTheta : Variation → Variation → Form)
    (variation : Variation) :
    symplecticCurrent deltaTheta variation variation = 0 := by
  simp [symplecticCurrent]

theorem symplecticCurrent_symmetric_shift
    {Form Variation : Type*} [AddCommGroup Form]
    (deltaTheta symmetricTerm : Variation → Variation → Form)
    (hsymmetric : ∀ first second,
      symmetricTerm first second = symmetricTerm second first)
    (first second : Variation) :
    symplecticCurrent
      (fun a b => deltaTheta a b + symmetricTerm a b)
      first second = symplecticCurrent deltaTheta first second := by
  unfold symplecticCurrent
  dsimp
  rw [hsymmetric first second]
  abel

end NoetherCharge


namespace NoetherCharge

theorem exact_current_finite_shift
    {Form : Type*} [AddCommGroup Form]
    (d : Form →+ Form) (current : Form)
    (potentialShifts : Finset Form) :
    current + d (∑ potential ∈ potentialShifts, potential) =
      current + ∑ potential ∈ potentialShifts, d potential := by
  rw [map_sum]

theorem symplecticCurrent_pointwise_symmetric_shift
    {Form Variation : Type*} [AddCommGroup Form]
    (deltaTheta symmetricTerm : Variation → Variation → Form)
    (hsymmetric : ∀ first second,
      symmetricTerm first second = symmetricTerm second first)
    (first second : Variation) :
    symplecticCurrent
      (fun a b => deltaTheta a b - symmetricTerm a b)
      first second = symplecticCurrent deltaTheta first second := by
  unfold symplecticCurrent
  dsimp
  rw [hsymmetric first second]
  abel

end NoetherCharge
