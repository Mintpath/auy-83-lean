/-
  Copyright (c) 2026 Joe Gallagher / Mintpath LLC.
  Released under MIT license as described in the file LICENSE.
  Authors: Joe Gallagher

  Formalization of fooling sets and information transfer measures
  from Sections II-III of AUY83.

  Defines two-way, left-going, right-going, and one-way fooling sets,
  and the corresponding information measures I_2FS, I_LFS, I_RFS, I_1FS.
  Also proves the basic comparison inequalities among these measures.
-/
import AUY83.Basic

open Finset

namespace AUY83

/-! ## Fooling Sets (Section II) -/

/-- A **two-way fooling set** for problem `P` with partition `π`.
    A set `A` of input assignments such that for all distinct `α, β ∈ A`,
    mixing the left part of one with the right part of the other produces
    disagreement on some output. Specifically, at least one of four conditions holds:
    1. `P.output j (αL, βR) ≠ P.output j β` for some `j ∈ Y_L`
    2. `P.output j (αL, βR) ≠ P.output j α` for some `j ∈ Y_L`
    3. `P.output j (βL, αR) ≠ P.output j α` for some `j ∈ Y_R`
    4. `P.output j (βL, αR) ≠ P.output j β` for some `j ∈ Y_R` -/
def IsTwoWayFoolingSet {n m : ℕ} (P : Problem n m) (π : ProbPartition n m)
    (A : Finset (Assignment n)) : Prop :=
  ∀ α ∈ A, ∀ β ∈ A, α ≠ β →
    -- The mixed assignment (α_L, β_R)
    let αLβR := combineAssign π.inputLeft α β
    -- The mixed assignment (β_L, α_R)
    let βLαR := combineAssign π.inputLeft β α
    -- At least one disagreement condition
    (∃ j ∈ π.outputLeft, P.output j αLβR ≠ P.output j β) ∨
    (∃ j ∈ π.outputLeft, P.output j αLβR ≠ P.output j α) ∨
    (∃ j, j ∉ π.outputLeft ∧ P.output j βLαR ≠ P.output j α) ∨
    (∃ j, j ∉ π.outputLeft ∧ P.output j βLαR ≠ P.output j β)

/-- A **left-going fooling set** for problem `P` with partition `π`.
    A pair `(A, βR)` where `A` is a set of input assignments and `βR` is a fixed
    right-side input assignment, such that for all distinct `αᵢ, αⱼ ∈ A`:
    mixing the left side of `αᵢ` with the right side `βR` disagrees with
    mixing the left side of `αⱼ` with `βR`, on some left-side output.
    This captures information that must flow from right to left. -/
def IsLeftGoingFoolingSet {n m : ℕ} (P : Problem n m) (π : ProbPartition n m)
    (A : Finset (Assignment n)) (βR : Assignment n) : Prop :=
  ∀ αi ∈ A, ∀ αj ∈ A, αi ≠ αj →
    let mixI := combineAssign π.inputLeft αi βR
    let mixJ := combineAssign π.inputLeft αj βR
    ∃ k ∈ π.outputLeft, P.output k mixI ≠ P.output k mixJ

/-- A **right-going fooling set** for problem `P` with partition `π`.
    Symmetric to `IsLeftGoingFoolingSet`: a pair `(A, βL)` where `βL` is a fixed
    left-side input assignment, and for all distinct `αᵢ, αⱼ ∈ A`,
    mixing `βL` with the right side of `αᵢ` disagrees with mixing `βL`
    with the right side of `αⱼ`, on some right-side output. -/
def IsRightGoingFoolingSet {n m : ℕ} (P : Problem n m) (π : ProbPartition n m)
    (A : Finset (Assignment n)) (βL : Assignment n) : Prop :=
  ∀ αi ∈ A, ∀ αj ∈ A, αi ≠ αj →
    let mixI := combineAssign π.inputLeft βL αi
    let mixJ := combineAssign π.inputLeft βL αj
    ∃ k, k ∉ π.outputLeft ∧ P.output k mixI ≠ P.output k mixJ

/-- A **one-way fooling set** is a set that is both a left-going and a right-going
    fooling set (possibly with different fixed assignments).
    More precisely, `A` can be decomposed as `A = A_L ∪ A_R` where `A_L` is
    left-going and `A_R` is right-going, and `|A| = |A_L| + |A_R|`.
    For simplicity, we define the one-way fooling set value as the maximum of
    left-going + right-going fooling set sizes. -/
def IsOneWayFoolingSetPair {n m : ℕ} (P : Problem n m) (π : ProbPartition n m)
    (AL : Finset (Assignment n)) (βR : Assignment n)
    (AR : Finset (Assignment n)) (βL : Assignment n) : Prop :=
  IsLeftGoingFoolingSet P π AL βR ∧ IsRightGoingFoolingSet P π AR βL

/-! ## Information Transfer Measures -/

/-- The maximum size of a two-way fooling set for problem `P` with partition `π`. -/
noncomputable def maxTwoWayFS {n m : ℕ} (P : Problem n m) (π : ProbPartition n m) : ℕ :=
  sSup {k : ℕ | ∃ A : Finset (Assignment n), IsTwoWayFoolingSet P π A ∧ A.card = k}

/-- The maximum size of a left-going fooling set for problem `P` with partition `π`. -/
noncomputable def maxLeftGoingFS {n m : ℕ} (P : Problem n m)
    (π : ProbPartition n m) : ℕ :=
  sSup {k : ℕ | ∃ A : Finset (Assignment n), ∃ βR : Assignment n,
    IsLeftGoingFoolingSet P π A βR ∧ A.card = k}

/-- The maximum size of a right-going fooling set for problem `P` with partition `π`. -/
noncomputable def maxRightGoingFS {n m : ℕ} (P : Problem n m)
    (π : ProbPartition n m) : ℕ :=
  sSup {k : ℕ | ∃ A : Finset (Assignment n), ∃ βL : Assignment n,
    IsRightGoingFoolingSet P π A βL ∧ A.card = k}

/-- The maximum one-way fooling set value for problem `P` with partition `π`:
    the maximum of `|A_L| + |A_R|` over all valid one-way fooling set pairs. -/
noncomputable def maxOneWayFS {n m : ℕ} (P : Problem n m)
    (π : ProbPartition n m) : ℕ :=
  sSup {k : ℕ | ∃ AL AR : Finset (Assignment n),
    ∃ βR βL : Assignment n,
    IsOneWayFoolingSetPair P π AL βR AR βL ∧ k = AL.card + AR.card}

/-- `I_2FS(P, π)`: the log₂ of the maximum two-way fooling set size. -/
noncomputable def I_2FS {n m : ℕ} (P : Problem n m) (π : ProbPartition n m) : ℝ :=
  Real.logb 2 (maxTwoWayFS P π)

/-- `I_LFS(P, π)`: the log₂ of the maximum left-going fooling set size. -/
noncomputable def I_LFS {n m : ℕ} (P : Problem n m) (π : ProbPartition n m) : ℝ :=
  Real.logb 2 (maxLeftGoingFS P π)

/-- `I_RFS(P, π)`: the log₂ of the maximum right-going fooling set size. -/
noncomputable def I_RFS {n m : ℕ} (P : Problem n m) (π : ProbPartition n m) : ℝ :=
  Real.logb 2 (maxRightGoingFS P π)

/-- `I_1FS(P, π)`: the log₂ of the maximum one-way fooling set value. -/
noncomputable def I_1FS {n m : ℕ} (P : Problem n m) (π : ProbPartition n m) : ℝ :=
  Real.logb 2 (maxOneWayFS P π)

/-! ## Theorem 1: Relationships Between Information Measures -/

/-
**Theorem 1, part (a)**: Left-going fooling set measure is at most the
    two-way fooling set measure. `I_LFS(P, π) ≤ I_2FS(P, π)`.
    Every left-going fooling set is also a two-way fooling set.
-/
theorem I_LFS_le_I_2FS {n m : ℕ} (P : Problem n m) (π : ProbPartition n m) :
    I_LFS P π ≤ I_2FS P π := by
  refine' div_le_div_of_nonneg_right ( Real.log_le_log _ _ ) ( Real.log_nonneg one_le_two );
  · refine' mod_cast lt_of_lt_of_le zero_lt_one ( le_csSup _ _ );
    · exact ⟨ 2 ^ n, by rintro k ⟨ A, βR, hA, rfl ⟩ ; exact le_trans ( Finset.card_le_univ _ ) ( by norm_num ) ⟩;
    · exact ⟨ { 0 }, 0, by unfold IsLeftGoingFoolingSet; aesop ⟩;
  · refine' mod_cast csSup_le _ _;
    · exact ⟨ 0, ⟨ ∅, by simp +decide [ IsLeftGoingFoolingSet ] ⟩ ⟩;
    · rintro _ ⟨ A, βR, hA, rfl ⟩;
      refine' le_csSup _ _;
      · exact ⟨ _, fun k hk => hk.choose_spec.2 ▸ Finset.card_le_univ _ ⟩;
      · use A.image ( fun α => combineAssign π.inputLeft α βR );
        unfold IsTwoWayFoolingSet IsLeftGoingFoolingSet at *;
        rw [ Finset.card_image_of_injOn ];
        · grind +splitImp;
        · intro α hα β hβ h_eq; specialize hA α hα β hβ; contrapose! hA; aesop;

/-
**Theorem 1, part (b)**: Right-going fooling set measure is at most the
    two-way fooling set measure. `I_RFS(P, π) ≤ I_2FS(P, π)`.
-/
theorem I_RFS_le_I_2FS {n m : ℕ} (P : Problem n m) (π : ProbPartition n m) :
    I_RFS P π ≤ I_2FS P π := by
  -- By definition of $I_RFS$ and $I_2FS$, it suffices to show that the maximum size of a right-going fooling set is less than or equal to the maximum size of a two-way fooling set.
  have h_max_right_le_max_two_way : maxRightGoingFS P π ≤ maxTwoWayFS P π := by
    apply csSup_le_csSup;
    · exact ⟨ _, fun k hk => hk.choose_spec.2 ▸ Finset.card_le_univ _ ⟩;
    · exact ⟨ _, ⟨ ∅, fun _ => Bool.true, by unfold IsRightGoingFoolingSet; aesop, rfl ⟩ ⟩;
    · rintro k ⟨ A, βL, hA, rfl ⟩;
      use A.image (fun α => combineAssign π.inputLeft βL α);
      unfold IsTwoWayFoolingSet IsRightGoingFoolingSet at *;
      constructor;
      · grind +splitImp;
      · rw [ Finset.card_image_of_injOn ];
        intro α hα β hβ h_eq; specialize hA α hα β hβ; contrapose! hA; aesop;
  by_cases h : maxRightGoingFS P π = 0 <;> by_cases h' : maxTwoWayFS P π = 0 <;> simp_all +decide [ I_RFS, I_2FS ];
  · exact Real.logb_nonneg ( by norm_num ) ( mod_cast Nat.one_le_iff_ne_zero.mpr h' );
  · gcongr ; norm_cast

end AUY83
