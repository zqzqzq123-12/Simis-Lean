import Mathlib

namespace Source_015

def hf_n0012 (m : ℕ) (p : Fin m → ℕ) (entries : Fin m → ℕ → ℕ) : (ℤ × ℤ) → WithTop ℕ := (
  fun ij =>
    let i := ij.1
    let j := ij.2
    if i ≤ 0 ∨ j ≤ 0 then 0
    else if i > (m : ℤ) then ⊤
    else if hrow : 0 < i ∧ i ≤ (m : ℤ) then
      let k : Fin m := ⟨i.toNat - 1, by omega⟩
      if j.toNat > p k then ⊤ else (entries k j.toNat : ℕ)
    else ⊤
)

end Source_015

namespace PaperExtension

def node_n0012_zeroBorder
    (tableau : ℕ → ℕ → WithTop ℕ) : ℕ → ℕ → WithTop ℕ :=
  fun row column =>
    if row = 0 ∨ column = 0 then 0 else tableau row column

theorem node_n0012_zeroBorder_top
    (tableau : ℕ → ℕ → WithTop ℕ) (column : ℕ) :
    node_n0012_zeroBorder tableau 0 column = 0 := by
  simp [node_n0012_zeroBorder]

theorem node_n0012_zeroBorder_left
    (tableau : ℕ → ℕ → WithTop ℕ) (row : ℕ) :
    node_n0012_zeroBorder tableau row 0 = 0 := by
  simp [node_n0012_zeroBorder]

end PaperExtension

namespace PaperProgress

theorem tableau_zero_boundary
    (m : ℕ) (shape : Fin m → ℕ) (entries : Fin m → ℕ → ℕ)
    (i j : ℤ) (h : i ≤ 0 ∨ j ≤ 0) :
    Source_015.hf_n0012 m shape entries (i, j) = 0 := by
  simp [Source_015.hf_n0012, h]

end PaperProgress

namespace PaperProgress

theorem tableau_outside_shape_top
    (m : ℕ) (shape : Fin m → ℕ) (entries : Fin m → ℕ → ℕ)
    (row : Fin m) (column : ℕ) (houtside : shape row < column) :
    Source_015.hf_n0012 m shape entries
      (((row.val + 1 : ℕ) : ℤ), (column : ℤ)) = ⊤ := by
  unfold Source_015.hf_n0012
  simp [houtside]
  omega

end PaperProgress

namespace PaperProgress

def insertIntoRow (value : ℕ) : List ℕ → List ℕ × Option ℕ
  | [] => ([value], none)
  | head :: tail =>
    if value < head then (value :: tail, some head)
    else
      let result := insertIntoRow value tail
      (head :: result.1, result.2)

theorem insertIntoRow_conserves_letters
    (value : ℕ) (row : List ℕ) :
    let result := insertIntoRow value row
    List.Perm (value :: row) (result.1 ++ result.2.toList) := by
  induction row with
  | nil => simp [insertIntoRow]
  | cons head tail ih =>
    by_cases h : value < head
    · simp only [insertIntoRow, h, ↓reduceIte, Option.toList_some,
        List.cons_append]
      exact (List.perm_append_comm : List.Perm
        ([head] ++ tail) (tail ++ [head])).cons value
    · simp only [insertIntoRow, h, ↓reduceIte]
      cases hresult : insertIntoRow value tail with
      | mk newRow bumped =>
        have htail : List.Perm (value :: tail)
            (newRow ++ bumped.toList) := by
          simpa [hresult] using ih
        simpa [hresult, List.cons_append] using
          (List.Perm.swap head value tail).trans (htail.cons head)

end PaperProgress

namespace PaperProgress

theorem insertIntoRow_newRow_members
    (value : ℕ) (row : List ℕ) (element : ℕ)
    (hmember : element ∈ (insertIntoRow value row).1) :
    element = value ∨ element ∈ row := by
  have hperm := insertIntoRow_conserves_letters value row
  cases hresult : insertIntoRow value row with
  | mk newRow bumped =>
    simp only [hresult] at hperm
    have hmember' : element ∈ newRow := by
      simpa [hresult] using hmember
    have hsource : element ∈ value :: row := by
      apply hperm.symm.mem_iff.mp
      exact List.mem_append.mpr (Or.inl hmember')
    simpa using hsource

theorem insertIntoRow_preserves_sorted
    (value : ℕ) (row : List ℕ) :
    row.Pairwise (· ≤ ·) →
      (insertIntoRow value row).1.Pairwise (· ≤ ·) := by
  induction row with
  | nil =>
    intro hrow
    simp [insertIntoRow]
  | cons head tail ih =>
    intro hrow
    rcases List.pairwise_cons.mp hrow with ⟨hhead, htail⟩
    by_cases h : value < head
    · simp only [insertIntoRow, h, ↓reduceIte]
      apply List.pairwise_cons.mpr
      constructor
      · intro element hmember
        exact (Nat.le_of_lt h).trans (hhead element hmember)
      · exact htail
    · have hresultSorted := ih htail
      cases hresult : insertIntoRow value tail with
      | mk newRow bumped =>
        simp only [insertIntoRow, h, ↓reduceIte, hresult]
        apply List.pairwise_cons.mpr
        constructor
        · intro element hmember
          have hmember' : element ∈ (insertIntoRow value tail).1 := by
            simpa [hresult] using hmember
          rcases insertIntoRow_newRow_members value tail element hmember' with
            heq | htailmember
          · rw [heq]
            exact Nat.le_of_not_gt h
          · exact hhead element htailmember
        · simpa [hresult] using hresultSorted

end PaperProgress

namespace PaperProgress

theorem insertIntoRow_length_balance
    (value : ℕ) (row : List ℕ) :
    (insertIntoRow value row).1.length +
      (insertIntoRow value row).2.toList.length = row.length + 1 := by
  have hperm := insertIntoRow_conserves_letters value row
  have hlength := hperm.length_eq
  simp only [List.length_cons, List.length_append] at hlength
  omega

end PaperProgress

namespace PaperProgress

def insertIntoTableau (value : ℕ) : List (List ℕ) → List (List ℕ)
  | [] => [[value]]
  | row :: rest =>
    let result := insertIntoRow value row
    result.1 :: match result.2 with
      | none => rest
      | some bumped => insertIntoTableau bumped rest

theorem insertIntoTableau_conserves_letters
    (value : ℕ) (tableau : List (List ℕ)) :
    List.Perm (value :: tableau.flatten)
      (insertIntoTableau value tableau).flatten := by
  induction tableau generalizing value with
  | nil => simp [insertIntoTableau]
  | cons row rest ih =>
    have hrow := insertIntoRow_conserves_letters value row
    cases hresult : insertIntoRow value row with
    | mk newRow bump =>
      simp only [hresult] at hrow
      cases bump with
      | none =>
        simp only [Option.toList_none, List.append_nil] at hrow
        simp only [insertIntoTableau, hresult, List.flatten_cons]
        exact hrow.append_right rest.flatten
      | some bumped =>
        simp only [Option.toList_some] at hrow
        simp only [insertIntoTableau, hresult, List.flatten_cons]
        have hfirst : List.Perm
            (value :: (row ++ rest.flatten))
            (newRow ++ (bumped :: rest.flatten)) := by
          simpa [List.cons_append, List.append_assoc] using
            hrow.append_right rest.flatten
        exact hfirst.trans ((ih bumped).append_left newRow)

theorem insertIntoTableau_preserves_row_sortedness
    (value : ℕ) (tableau : List (List ℕ))
    (hsorted : ∀ row ∈ tableau, row.Pairwise (· ≤ ·)) :
    ∀ row ∈ insertIntoTableau value tableau,
      row.Pairwise (· ≤ ·) := by
  induction tableau generalizing value with
  | nil =>
    intro row hmember
    simp only [insertIntoTableau, List.mem_cons, List.not_mem_nil, or_false]
      at hmember
    subst row
    simp
  | cons first rest ih =>
    intro row hmember
    have hfirst : first.Pairwise (· ≤ ·) := hsorted first (by simp)
    have hrest : ∀ r ∈ rest, r.Pairwise (· ≤ ·) := by
      intro r hr
      exact hsorted r (by simp [hr])
    cases hresult : insertIntoRow value first with
    | mk newRow bump =>
      simp only [insertIntoTableau, hresult, List.mem_cons] at hmember
      rcases hmember with heq | hmember
      · subst row
        have hnew := insertIntoRow_preserves_sorted value first hfirst
        simpa [hresult] using hnew
      · cases bump with
        | none => exact hrest row hmember
        | some bumped => exact ih bumped hrest row hmember

end PaperProgress

namespace PaperProgress

theorem insertIntoTableau_size_increases_one
    (value : ℕ) (tableau : List (List ℕ)) :
    (insertIntoTableau value tableau).flatten.length =
      tableau.flatten.length + 1 := by
  have h := (insertIntoTableau_conserves_letters value tableau).length_eq
  simpa using h.symm

end PaperProgress

namespace PaperProgress

def insertWord (values : List ℕ) (tableau : List (List ℕ)) :
    List (List ℕ) :=
  match values with
  | [] => tableau
  | value :: rest => insertIntoTableau value (insertWord rest tableau)

theorem insertWord_conserves_letters
    (values : List ℕ) (tableau : List (List ℕ)) :
    List.Perm (values ++ tableau.flatten)
      (insertWord values tableau).flatten := by
  induction values with
  | nil => simp [insertWord]
  | cons value rest ih =>
      simpa only [List.cons_append, insertWord] using
        (ih.cons value).trans
          (insertIntoTableau_conserves_letters value
            (insertWord rest tableau))

theorem insertWord_size
    (values : List ℕ) (tableau : List (List ℕ)) :
    (insertWord values tableau).flatten.length =
      values.length + tableau.flatten.length := by
  have h := (insertWord_conserves_letters values tableau).length_eq
  simpa using h.symm

theorem insertWord_preserves_row_sortedness
    (values : List ℕ) (tableau : List (List ℕ))
    (hsorted : ∀ row ∈ tableau, row.Pairwise (· ≤ ·)) :
    ∀ row ∈ insertWord values tableau,
      row.Pairwise (· ≤ ·) := by
  induction values with
  | nil => simpa [insertWord] using hsorted
  | cons value rest ih =>
      exact insertIntoTableau_preserves_row_sortedness value
        (insertWord rest tableau) ih

end PaperProgress
