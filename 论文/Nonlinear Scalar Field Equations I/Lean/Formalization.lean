import Mathlib

namespace Source_002

def hf_n0010 (f : ℝ → ℝ) (u : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, ContDiff ℝ 2 u ∧ (iteratedDeriv 2 u) x = f (u x)

end Source_002

namespace PaperExtension

def node_n0002_semilinearResidual
    {Space : Type*}
    (laplacian : (Space → ℝ) → Space → ℝ)
    (mass : ℝ) (powerMinusOne : ℕ)
    (u : Space → ℝ) (x : Space) : ℝ :=
  -laplacian u x + mass * u x -
    2 * |u x| ^ powerMinusOne * u x

end PaperExtension

namespace PaperProgress

theorem semilinearResidual_zero_iff
    {Space : Type*}
    (laplacian : (Space → ℝ) → Space → ℝ)
    (mass : ℝ) (powerMinusOne : ℕ)
    (u : Space → ℝ) (x : Space) :
    PaperExtension.node_n0002_semilinearResidual
      laplacian mass powerMinusOne u x = 0 ↔
    -laplacian u x + mass * u x =
      2 * |u x| ^ powerMinusOne * u x := by
  unfold PaperExtension.node_n0002_semilinearResidual
  constructor <;> intro h <;> linarith

end PaperProgress

namespace PaperProgress

theorem zeroSolution_of_zeroLaplacian
    {Space : Type*}
    (laplacian : (Space → ℝ) → Space → ℝ)
    (mass : ℝ) (powerMinusOne : ℕ)
    (hzero : ∀ x, laplacian (fun _ => 0) x = 0) (x : Space) :
    PaperExtension.node_n0002_semilinearResidual
      laplacian mass powerMinusOne (fun _ => 0) x = 0 := by
  simp [PaperExtension.node_n0002_semilinearResidual, hzero]

end PaperProgress

namespace PaperProgress

theorem constantField_solution_iff_algebraic_balance
    {Space : Type*}
    (laplacian : (Space → ℝ) → Space → ℝ)
    (mass constant : ℝ) (powerMinusOne : ℕ)
    (x : Space)
    (hconstant : laplacian (fun _ => constant) x = 0) :
    PaperExtension.node_n0002_semilinearResidual
      laplacian mass powerMinusOne (fun _ => constant) x = 0 ↔
      mass * constant = 2 * |constant| ^ powerMinusOne * constant := by
  simp only [PaperExtension.node_n0002_semilinearResidual,
    hconstant, neg_zero, zero_add]
  constructor <;> intro h <;> linarith

end PaperProgress

namespace PaperProgress

theorem constantODE_solution_iff_root (force : ℝ → ℝ) (constant : ℝ) :
    Source_002.hf_n0010 force (fun _ => constant) ↔ force constant = 0 := by
  constructor
  · intro h
    have hzero := (h 0).2
    simpa [iteratedDeriv_const] using hzero.symm
  · intro hroot x
    constructor
    · exact contDiff_const
    · simpa [iteratedDeriv_const] using hroot.symm

end PaperProgress

namespace PaperProgress

theorem scalarODE_energy_conserved
    (force potential trajectory : ℝ → ℝ)
    (htrajectory : ∀ t, DifferentiableAt ℝ trajectory t)
    (hequation : ∀ t, HasDerivAt (deriv trajectory)
      (force (trajectory t)) t)
    (hpotential : ∀ x, HasDerivAt potential (force x) x)
    (t : ℝ) :
    (deriv trajectory t) ^ 2 / 2 - potential (trajectory t) =
      (deriv trajectory 0) ^ 2 / 2 - potential (trajectory 0) := by
  let energy : ℝ → ℝ := fun x =>
    (deriv trajectory x) ^ 2 / 2 - potential (trajectory x)
  have henergy (x : ℝ) : HasDerivAt energy 0 x := by
    have hvelocity := hequation x
    have hsquare := hvelocity.mul hvelocity
    have hscaled := hsquare.div_const (2 : ℝ)
    have hcomposed := (hpotential (trajectory x)).comp x
      ((htrajectory x).hasDerivAt)
    convert hscaled.sub hcomposed using 1
    · funext y
      simp [energy, Pi.sub_apply, pow_two]
    · ring
  have hdifferentiable : Differentiable ℝ energy :=
    fun x => (henergy x).differentiableAt
  have hderiv (x : ℝ) : deriv energy x = 0 := (henergy x).deriv
  exact (is_const_of_deriv_eq_zero hdifferentiable hderiv t 0)

end PaperProgress

namespace PaperProgress

theorem scalarODE_energy_conserved_from_source
    (force potential trajectory : ℝ → ℝ)
    (hequation : Source_002.hf_n0010 force trajectory)
    (hpotential : ∀ x, HasDerivAt potential (force x) x)
    (t : ℝ) :
    (deriv trajectory t) ^ 2 / 2 - potential (trajectory t) =
      (deriv trajectory 0) ^ 2 / 2 - potential (trajectory 0) := by
  have hsmooth : ContDiff ℝ 2 trajectory := (hequation 0).1
  have htrajectory : Differentiable ℝ trajectory := by
    simpa [iteratedDeriv_zero] using
      ((hsmooth.of_le (by norm_num)).differentiable_iteratedDeriv' 0)
  have hvelocity : Differentiable ℝ (deriv trajectory) := by
    simpa [iteratedDeriv_one] using
      (hsmooth.differentiable_iteratedDeriv' 1)
  have hsecond (x : ℝ) :
      deriv (deriv trajectory) x = force (trajectory x) := by
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using
      (hequation x).2
  apply scalarODE_energy_conserved force potential trajectory
    (fun x => htrajectory x)
    (fun x => by simpa [hsecond x] using (hvelocity x).hasDerivAt)
    hpotential t

end PaperProgress

namespace PaperProgress

theorem scalarODE_speed_bound_from_conserved_energy
    (force potential trajectory : ℝ → ℝ)
    (hequation : Source_002.hf_n0010 force trajectory)
    (hpotential : ∀ x, HasDerivAt potential (force x) x)
    (time upperPotential : ℝ)
    (hupper : potential (trajectory time) ≤ upperPotential) :
    (deriv trajectory time) ^ 2 ≤
      (deriv trajectory 0) ^ 2 -
        2 * potential (trajectory 0) + 2 * upperPotential := by
  have henergy := scalarODE_energy_conserved_from_source
    force potential trajectory hequation hpotential time
  linarith

end PaperProgress

namespace PaperProgress

theorem scalarODE_trajectory_avoids_forbidden_potential
    (force potential trajectory : ℝ → ℝ)
    (hequation : Source_002.hf_n0010 force trajectory)
    (hpotential : ∀ x, HasDerivAt potential (force x) x)
    (time forbidden : ℝ)
    (hforbidden : potential forbidden <
      potential (trajectory 0) - (deriv trajectory 0) ^ 2 / 2) :
    trajectory time ≠ forbidden := by
  intro heq
  have henergy := scalarODE_energy_conserved_from_source
    force potential trajectory hequation hpotential time
  rw [heq] at henergy
  have hkinetic := sq_nonneg (deriv trajectory time)
  nlinarith

end PaperProgress


namespace PaperProgress

theorem scalarODE_turning_point_of_potential_level
    (force potential trajectory : ℝ → ℝ)
    (hequation : Source_002.hf_n0010 force trajectory)
    (hpotential : ∀ x, HasDerivAt potential (force x) x)
    (time : ℝ)
    (hlevel : potential (trajectory time) =
      potential (trajectory 0) - (deriv trajectory 0) ^ 2 / 2) :
    deriv trajectory time = 0 := by
  have henergy := scalarODE_energy_conserved_from_source
    force potential trajectory hequation hpotential time
  rw [hlevel] at henergy
  nlinarith [sq_nonneg (deriv trajectory time)]

end PaperProgress
