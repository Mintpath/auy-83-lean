/-
  Copyright (c) 2026 Joe Gallagher / Mintpath LLC.
  Released under MIT license as described in the file LICENSE.
  Authors: Joe Gallagher

  Formalization of "On Notions of Information Transfer in VLSI Circuits"
  by Aho, Ullman, and Yannakakis (1983).

  This file contains core definitions: problems, assignments, partitions,
  and communication matrices.
-/
import Mathlib

open Finset

namespace AUY83

/-! ## Core Types -/

/-- A Boolean function on `n` variables. -/
abbrev BoolFun (n : ℕ) := (Fin n → Bool) → Bool

/-- An assignment to `n` Boolean variables. -/
abbrev Assignment (n : ℕ) := Fin n → Bool

/-! ## Problems -/

/-- A problem `P = (X, Y)` with `n` input variables and `m` output variables.
    Each output variable `yⱼ` is a Boolean function of the inputs. -/
structure Problem (n m : ℕ) where
  /-- The `j`-th output function. -/
  output : Fin m → BoolFun n

/-! ## Partitions -/

/-- A partition of a problem's variables into left and right sides.
    Both input variables and output variables are divided. -/
structure ProbPartition (n m : ℕ) where
  /-- The set of input variables assigned to the left side. -/
  inputLeft : Finset (Fin n)
  /-- The set of output variables assigned to the left side. -/
  outputLeft : Finset (Fin m)

/-- The right-side input variables (complement of `inputLeft`). -/
def ProbPartition.inputRight {n m : ℕ} (π : ProbPartition n m) : Finset (Fin n) :=
  Finset.univ \ π.inputLeft

/-- The right-side output variables (complement of `outputLeft`). -/
def ProbPartition.outputRight {n m : ℕ} (π : ProbPartition n m) : Finset (Fin m) :=
  Finset.univ \ π.outputLeft

/-! ## Variable Partitions for Boolean Functions -/

/-- A partition of variables `{0, ..., n-1}` into left (S) and right (S̄) for
    a single Boolean function. Used in Section IV for communication matrices. -/
structure VarPartition (n : ℕ) where
  /-- Variables on the left side. -/
  left : Finset (Fin n)

/-- The right-side variables (complement of `left`). -/
def VarPartition.right {n : ℕ} (S : VarPartition n) : Finset (Fin n) :=
  Finset.univ \ S.left

/-! ## Assignment Operations -/

/-- Combine two assignments by taking values from `αL` on the left-side variables
    (those in `S`) and from `αR` on the right-side variables. This models the
    "mixed" input `(αᵢ)_L ∪ (αⱼ)_R` in the paper. -/
def combineAssign {n : ℕ} (S : Finset (Fin n)) (αL αR : Assignment n) :
    Assignment n :=
  fun i => if i ∈ S then αL i else αR i

/-- The restriction of an assignment to the left side of a partition.
    We represent this as the original assignment, noting that only
    the left-side values are "used". -/
def restrictLeft {n : ℕ} (_S : Finset (Fin n)) (α : Assignment n) :
    Assignment n := α

/-- Two assignments agree on all variables in a given set. -/
def agreeOn {n : ℕ} (S : Finset (Fin n)) (α β : Assignment n) : Prop :=
  ∀ i ∈ S, α i = β i

instance {n : ℕ} {S : Finset (Fin n)} {α β : Assignment n} :
    Decidable (agreeOn S α β) := by
  unfold agreeOn
  exact Nat.decidableForallFin fun i => i ∈ S → α i = β i

/-! ## Communication Matrix -/

/-- The communication matrix entry `M(f, S)[αL, αR]`.
    Given a Boolean function `f`, a variable partition `S`, a left assignment `αL`,
    and a right assignment `αR`, the entry is `f` evaluated on the combined input
    that takes left-side variables from `αL` and right-side variables from `αR`. -/
def commMatrixEntry {n : ℕ} (f : BoolFun n) (S : VarPartition n)
    (αL αR : Assignment n) : Bool :=
  f (combineAssign S.left αL αR)

/-- The communication matrix `M(f, S)` as a function.
    Rows are indexed by left assignments, columns by right assignments.
    The entry `M(f,S)(αL, αR) = f(αL |_S ∪ αR |_S̄)`. -/
def commMatrix {n : ℕ} (f : BoolFun n) (S : VarPartition n) :
    Assignment n → Assignment n → Bool :=
  commMatrixEntry f S

/-- Two left assignments are equivalent for partition `S` if they agree
    on all left-side variables. -/
def leftEquiv {n : ℕ} (S : VarPartition n) (α β : Assignment n) : Prop :=
  agreeOn S.left α β

/-- Two right assignments are equivalent for partition `S` if they agree
    on all right-side variables. -/
def rightEquiv {n : ℕ} (S : VarPartition n) (α β : Assignment n) : Prop :=
  agreeOn S.right α β

/-- The communication matrix entry depends only on the left-side values of
    the first argument and the right-side values of the second argument. -/
theorem commMatrixEntry_congr {n : ℕ} (f : BoolFun n) (S : VarPartition n)
    {αL αL' αR αR' : Assignment n}
    (hL : leftEquiv S αL αL') (hR : rightEquiv S αR αR') :
    commMatrixEntry f S αL αR = commMatrixEntry f S αL' αR' := by
  unfold commMatrixEntry combineAssign
  congr 1; ext i
  unfold leftEquiv rightEquiv agreeOn VarPartition.right at *
  simp only [mem_sdiff, mem_univ, true_and] at hR
  split_ifs with h
  · exact hL i h
  · exact hR i h

end AUY83
