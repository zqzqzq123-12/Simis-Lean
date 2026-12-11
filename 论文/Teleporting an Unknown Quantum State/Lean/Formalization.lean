import Mathlib

namespace PaperExtension

def node_n0016_bellShiftIndex
    (dimension shift coordinate : ℕ) : ℕ :=
  (coordinate + shift) % dimension

theorem node_n0016_bellShiftIndex_lt
    (dimension shift coordinate : ℕ)
    (hdimension : 0 < dimension) :
    node_n0016_bellShiftIndex dimension shift coordinate < dimension := by
  exact Nat.mod_lt _ hdimension

end PaperExtension

namespace PaperProgress

theorem bellShift_periodic
    (dimension shift coordinate : ℕ)
    (hdimension : 0 < dimension) :
    PaperExtension.node_n0016_bellShiftIndex
        dimension (shift + dimension) coordinate =
      PaperExtension.node_n0016_bellShiftIndex
        dimension shift coordinate := by
  unfold PaperExtension.node_n0016_bellShiftIndex
  rw [← Nat.add_assoc]
  simp [Nat.add_mod]

end PaperProgress

namespace PaperProgress

theorem bellShift_compose
    (dimension first second coordinate : ℕ) :
    PaperExtension.node_n0016_bellShiftIndex dimension first
        (PaperExtension.node_n0016_bellShiftIndex dimension second coordinate) =
      PaperExtension.node_n0016_bellShiftIndex dimension
        (first + second) coordinate := by
  simp [PaperExtension.node_n0016_bellShiftIndex,
    Nat.add_mod, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

end PaperProgress

namespace PaperProgress

def bellPhase (phase bit : Fin 2) : ℂ :=
  if phase = 1 ∧ bit = 1 then -1 else 1

def bellAmplitude (shift phase first second : Fin 2) : ℂ :=
  if second = first + shift then bellPhase phase first else 0

def eprAmplitude (second third : Fin 2) : ℂ :=
  if second = third then 1 else 0

def unnormalizedBobState
    (input : Fin 2 → ℂ) (shift phase third : Fin 2) : ℂ :=
  ∑ first : Fin 2, ∑ second : Fin 2,
    input first * bellAmplitude shift phase first second *
      eprAmplitude second third

def correctedBobState
    (input : Fin 2 → ℂ) (shift phase third : Fin 2) : ℂ :=
  bellPhase phase third *
    unnormalizedBobState input shift phase (third + shift)

theorem bellMeasurement_correction_recovers_input
    (input : Fin 2 → ℂ) (shift phase third : Fin 2) :
    correctedBobState input shift phase third = input third := by
  fin_cases shift <;> fin_cases phase <;> fin_cases third <;>
    simp [correctedBobState, unnormalizedBobState,
      bellAmplitude, bellPhase, eprAmplitude, Fin.sum_univ_two]

theorem normalizedBellMeasurement_correction
    (input : Fin 2 → ℂ) (shift phase third : Fin 2) :
    bellPhase phase third *
      ((1 / 2 : ℂ) * unnormalizedBobState input shift phase (third + shift)) =
    (1 / 2 : ℂ) * input third := by
  have h := bellMeasurement_correction_recovers_input input shift phase third
  unfold correctedBobState at h
  calc
    _ = (1 / 2 : ℂ) *
          (bellPhase phase third * unnormalizedBobState input shift phase (third + shift)) := by
            ring
    _ = (1 / 2 : ℂ) * input third := by rw [h]

end PaperProgress

namespace PaperProgress

theorem bellAmplitudes_orthogonal
    (firstShift firstPhase secondShift secondPhase : Fin 2) :
    (∑ a : Fin 2, ∑ b : Fin 2,
      star (bellAmplitude firstShift firstPhase a b) *
        bellAmplitude secondShift secondPhase a b) =
    if firstShift = secondShift ∧ firstPhase = secondPhase then (2 : ℂ) else 0 := by
  fin_cases firstShift <;> fin_cases firstPhase <;>
    fin_cases secondShift <;> fin_cases secondPhase <;>
    simp [bellAmplitude, bellPhase, Fin.sum_univ_two] <;> norm_num

end PaperProgress

namespace PaperProgress

theorem bellMeasurement_outcome_probability_quarter
    (input : Fin 2 → ℂ)
    (hnormalized : Complex.normSq (input 0) +
      Complex.normSq (input 1) = 1)
    (shift phase : Fin 2) :
    (∑ third : Fin 2,
      Complex.normSq ((1 / 2 : ℂ) *
        unnormalizedBobState input shift phase third)) = 1 / 4 := by
  fin_cases shift <;> fin_cases phase <;>
    simp [unnormalizedBobState, bellAmplitude, bellPhase,
      eprAmplitude, Fin.sum_univ_two, Complex.normSq_mul] <;>
    nlinarith

end PaperProgress

namespace PaperProgress

theorem bellMeasurement_probabilities_sum_to_one
    (input : Fin 2 → ℂ)
    (hnormalized : Complex.normSq (input 0) +
      Complex.normSq (input 1) = 1) :
    (∑ shift : Fin 2, ∑ phase : Fin 2, ∑ third : Fin 2,
      Complex.normSq ((1 / 2 : ℂ) *
        unnormalizedBobState input shift phase third)) = 1 := by
  simp_rw [bellMeasurement_outcome_probability_quarter input hnormalized]
  norm_num [Fin.sum_univ_two]

end PaperProgress

namespace PaperProgress

def generalizedBobState
    {Index : Type*} [Fintype Index] [DecidableEq Index]
    [AddCommGroup Index]
    (input : Index → ℂ) (phase : Index → Index → ℂ)
    (shift label coordinate : Index) : ℂ :=
  ∑ first : Index, ∑ second : Index,
    input first *
      (if second = first + shift then phase label first else 0) *
      (if second = coordinate then 1 else 0)

theorem generalizedBobState_shift
    {Index : Type*} [Fintype Index] [DecidableEq Index]
    [AddCommGroup Index]
    (input : Index → ℂ) (phase : Index → Index → ℂ)
    (shift label coordinate : Index) :
    generalizedBobState input phase shift label (coordinate + shift) =
      input coordinate * phase label coordinate := by
  simp [generalizedBobState, add_right_cancel_iff]

theorem generalizedTeleportation_recovers_input
    {Index : Type*} [Fintype Index] [DecidableEq Index]
    [AddCommGroup Index]
    (input : Index → ℂ) (phase : Index → Index → ℂ)
    (hphase : ∀ label coordinate, phase label coordinate ≠ 0)
    (shift label coordinate : Index) :
    (phase label coordinate)⁻¹ *
      generalizedBobState input phase shift label (coordinate + shift) =
        input coordinate := by
  rw [generalizedBobState_shift]
  field_simp [hphase label coordinate]

end PaperProgress

namespace PaperProgress

noncomputable def cyclicFourierPhase
    (dimension : ℕ) (label coordinate : ZMod dimension) : ℂ :=
  Complex.exp (Complex.I *
    ((2 * Real.pi * (label.val : ℝ) * (coordinate.val : ℝ) /
      (dimension : ℝ) : ℝ)))

theorem finite_cyclic_teleportation_recovers_input
    (dimension : ℕ) [NeZero dimension]
    (input : ZMod dimension → ℂ)
    (shift label coordinate : ZMod dimension) :
    (cyclicFourierPhase dimension label coordinate)⁻¹ *
      generalizedBobState input (cyclicFourierPhase dimension)
        shift label (coordinate + shift) = input coordinate := by
  apply generalizedTeleportation_recovers_input
  intro measuredLabel measuredCoordinate
  exact Complex.exp_ne_zero _

end PaperProgress

namespace PaperProgress

theorem cyclicFourierPhase_normSq_one
    (dimension : ℕ) (label coordinate : ZMod dimension) :
    Complex.normSq (cyclicFourierPhase dimension label coordinate) = 1 := by
  unfold cyclicFourierPhase
  rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_I_mul_ofReal]
  norm_num

theorem finite_cyclic_teleportation_preserves_normSq
    (dimension : ℕ) [NeZero dimension]
    (input : ZMod dimension → ℂ)
    (shift label coordinate : ZMod dimension) :
    Complex.normSq
      ((cyclicFourierPhase dimension label coordinate)⁻¹ *
        generalizedBobState input (cyclicFourierPhase dimension)
          shift label (coordinate + shift)) =
      Complex.normSq (input coordinate) := by
  rw [finite_cyclic_teleportation_recovers_input]

end PaperProgress

namespace PaperProgress

theorem corrected_bell_branch_probability_quarter
    (input : Fin 2 → ℂ)
    (hnormalized : Complex.normSq (input 0) +
      Complex.normSq (input 1) = 1)
    (shift phase : Fin 2) :
    (∑ coordinate : Fin 2,
      Complex.normSq ((1 / 2 : ℂ) *
        correctedBobState input shift phase coordinate)) = 1 / 4 := by
  simp_rw [bellMeasurement_correction_recovers_input]
  simp only [Fin.sum_univ_two, Complex.normSq_mul]
  norm_num at hnormalized ⊢
  nlinarith

end PaperProgress


namespace PaperProgress

theorem unnormalizedBobState_add
    (firstInput secondInput : Fin 2 → ℂ)
    (shift phase third : Fin 2) :
    unnormalizedBobState (fun bit => firstInput bit + secondInput bit)
      shift phase third =
      unnormalizedBobState firstInput shift phase third +
        unnormalizedBobState secondInput shift phase third := by
  simp [unnormalizedBobState, add_mul, Finset.sum_add_distrib]

theorem correctedBobState_add
    (firstInput secondInput : Fin 2 → ℂ)
    (shift phase third : Fin 2) :
    correctedBobState (fun bit => firstInput bit + secondInput bit)
      shift phase third =
      correctedBobState firstInput shift phase third +
        correctedBobState secondInput shift phase third := by
  simp [correctedBobState, unnormalizedBobState_add, mul_add]

end PaperProgress
