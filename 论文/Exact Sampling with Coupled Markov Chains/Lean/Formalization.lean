import Mathlib

namespace CouplingFromPast

theorem endpoints_determine_monotone_update
    {State : Type*} [PartialOrder State]
    (update : State → State) (hmono : Monotone update)
    (bottom top : State)
    (hbottom : ∀ state, bottom ≤ state)
    (htop : ∀ state, state ≤ top)
    (hmeet : update bottom = update top) :
    ∀ state, update state = update bottom := by
  intro state
  apply le_antisymm
  · calc
      update state ≤ update top := hmono (htop state)
      _ = update bottom := hmeet.symm
  · exact hmono (hbottom state)

end CouplingFromPast

namespace PaperExtension

def node_n0015_isCoalescenceTime
    {State : Type*} (update : ℕ → State → State)
    (bottom top : State) (time : ℕ) : Prop :=
  update time bottom = update time top ∧
    ∀ earlier, earlier < time →
      update earlier bottom ≠ update earlier top

end PaperExtension

namespace CouplingFromPast

theorem endpoint_coalescence_iff_all_states
    {State : Type*} [PartialOrder State]
    (update : ℕ → State → State)
    (hmonotone : ∀ time, Monotone (update time))
    (bottom top : State)
    (hbottom : ∀ state, bottom ≤ state)
    (htop : ∀ state, state ≤ top)
    (time : ℕ) :
    update time bottom = update time top ↔
      ∀ state, update time state = update time bottom := by
  constructor
  · intro hmeet
    exact endpoints_determine_monotone_update
      (update time) (hmonotone time) bottom top hbottom htop hmeet
  · intro hconstant
    exact (hconstant top).symm

theorem endpoint_coalescence_times_eq_all_states
    {State : Type*} [PartialOrder State]
    (update : ℕ → State → State)
    (hmonotone : ∀ time, Monotone (update time))
    (bottom top : State)
    (hbottom : ∀ state, bottom ≤ state)
    (htop : ∀ state, state ≤ top) :
    {time : ℕ | update time bottom = update time top} =
      {time : ℕ | ∀ state, update time state = update time bottom} := by
  ext time
  exact endpoint_coalescence_iff_all_states
    update hmonotone bottom top hbottom htop time

theorem first_endpoint_coalescence_eq_first_all_states
    {State : Type*} [PartialOrder State]
    (update : ℕ → State → State)
    (hmonotone : ∀ time, Monotone (update time))
    (bottom top : State)
    (hbottom : ∀ state, bottom ≤ state)
    (htop : ∀ state, state ≤ top) :
    sInf {time : ℕ | update time bottom = update time top} =
      sInf {time : ℕ | ∀ state, update time state = update time bottom} := by
  rw [endpoint_coalescence_times_eq_all_states
    update hmonotone bottom top hbottom htop]

end CouplingFromPast

namespace CouplingFromPast

theorem first_coalescence_iff_all_states
    {State : Type*} [PartialOrder State]
    (update : ℕ → State → State)
    (hmonotone : ∀ time, Monotone (update time))
    (bottom top : State)
    (hbottom : ∀ state, bottom ≤ state)
    (htop : ∀ state, state ≤ top)
    (time : ℕ) :
    PaperExtension.node_n0015_isCoalescenceTime update bottom top time ↔
      (∀ state, update time state = update time bottom) ∧
      (∀ earlier, earlier < time →
        ¬ ∀ state, update earlier state = update earlier bottom) := by
  constructor
  · rintro ⟨hcurrent, hbefore⟩
    constructor
    · exact (endpoint_coalescence_iff_all_states
        update hmonotone bottom top hbottom htop time).mp hcurrent
    · intro earlier hlt hall
      exact hbefore earlier hlt
        ((endpoint_coalescence_iff_all_states
          update hmonotone bottom top hbottom htop earlier).mpr hall)
  · rintro ⟨hcurrent, hbefore⟩
    constructor
    · exact (endpoint_coalescence_iff_all_states
        update hmonotone bottom top hbottom htop time).mpr hcurrent
    · intro earlier hlt hmeet
      exact hbefore earlier hlt
        ((endpoint_coalescence_iff_all_states
          update hmonotone bottom top hbottom htop earlier).mp hmeet)

end CouplingFromPast

namespace CouplingFromPast

theorem coalescence_time_unique
    {State : Type*} (update : ℕ → State → State)
    (bottom top : State) (first second : ℕ)
    (hfirst : PaperExtension.node_n0015_isCoalescenceTime update bottom top first)
    (hsecond : PaperExtension.node_n0015_isCoalescenceTime update bottom top second) :
    first = second := by
  rcases lt_trichotomy first second with h | h | h
  · exact False.elim ((hsecond.2 first h) hfirst.1)
  · exact h
  · exact False.elim ((hfirst.2 second h) hsecond.1)

end CouplingFromPast

namespace CouplingFromPast

theorem coalescence_persists_after_further_updates
    {State : Type*} [PartialOrder State]
    (coupledUpdate furtherUpdate : State → State)
    (hmonotone : Monotone coupledUpdate)
    (bottom top : State)
    (hbottom : ∀ state, bottom ≤ state)
    (htop : ∀ state, state ≤ top)
    (hmeet : coupledUpdate bottom = coupledUpdate top) :
    ∀ state, furtherUpdate (coupledUpdate state) =
      furtherUpdate (coupledUpdate bottom) := by
  intro state
  rw [endpoints_determine_monotone_update
    coupledUpdate hmonotone bottom top hbottom htop hmeet state]

end CouplingFromPast

namespace CouplingFromPast

theorem first_coalescence_time_is_coalescent
    {State : Type*} (update : ℕ → State → State)
    (bottom top : State)
    (hexists : ∃ time, update time bottom = update time top) :
    update (sInf {time : ℕ | update time bottom = update time top}) bottom =
      update (sInf {time : ℕ | update time bottom = update time top}) top := by
  exact Nat.sInf_mem hexists

theorem first_coalescence_time_minimal
    {State : Type*} (update : ℕ → State → State)
    (bottom top : State)
    (time : ℕ) (hmeet : update time bottom = update time top) :
    sInf {candidate : ℕ | update candidate bottom = update candidate top} ≤ time := by
  exact Nat.sInf_le hmeet

end CouplingFromPast

namespace CouplingFromPast

def composedUpdates {State : Type*} :
    List (State → State) → State → State
  | [] => id
  | update :: rest => composedUpdates rest ∘ update

theorem composedUpdates_append
    {State : Type*} (first second : List (State → State)) :
    composedUpdates (first ++ second) =
      composedUpdates second ∘ composedUpdates first := by
  induction first with
  | nil =>
      funext state
      simp [composedUpdates]
  | cons update rest ih =>
      simp only [List.cons_append, composedUpdates]
      rw [ih]
      rfl

theorem composedUpdates_monotone
    {State : Type*} [PartialOrder State]
    (updates : List (State → State))
    (hupdates : ∀ update ∈ updates, Monotone update) :
    Monotone (composedUpdates updates) := by
  revert hupdates
  induction updates with
  | nil =>
      intro _
      intro first second horder
      simpa [composedUpdates] using horder
  | cons update rest ih =>
      intro hupdates
      have hfirst : Monotone update := hupdates update (by simp)
      have hrest : ∀ other ∈ rest, Monotone other := by
        intro other hmem
        exact hupdates other (by simp [hmem])
      simpa [composedUpdates] using (ih hrest).comp hfirst

theorem endpoints_determine_composed_updates
    {State : Type*} [PartialOrder State]
    (updates : List (State → State))
    (hupdates : ∀ update ∈ updates, Monotone update)
    (bottom top : State)
    (hbottom : ∀ state, bottom ≤ state)
    (htop : ∀ state, state ≤ top)
    (hmeet : composedUpdates updates bottom =
      composedUpdates updates top) :
    ∀ state, composedUpdates updates state =
      composedUpdates updates bottom := by
  exact endpoints_determine_monotone_update
    (composedUpdates updates)
    (composedUpdates_monotone updates hupdates)
    bottom top hbottom htop hmeet

theorem composedUpdates_coalescence_persists
    {State : Type*} [PartialOrder State]
    (first second : List (State → State))
    (hfirst : ∀ update ∈ first, Monotone update)
    (bottom top : State)
    (hbottom : ∀ state, bottom ≤ state)
    (htop : ∀ state, state ≤ top)
    (hmeet : composedUpdates first bottom =
      composedUpdates first top) :
    ∀ state, composedUpdates (first ++ second) state =
      composedUpdates (first ++ second) bottom := by
  intro state
  rw [composedUpdates_append]
  exact congrArg (composedUpdates second)
    (endpoints_determine_composed_updates
      first hfirst bottom top hbottom htop hmeet state)

end CouplingFromPast
