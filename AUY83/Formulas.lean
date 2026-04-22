/-
  Copyright (c) 2026 Joe Gallagher / Mintpath LLC.
  Released under MIT license as described in the file LICENSE.
  Authors: Joe Gallagher

  Formalization of Boolean formulas and their relationship to protocol trees,
  from Section IV of AUY83.

  Key results:
  - Every Boolean function has a formula computing it (DNF construction)
  - A formula can be converted to a valid protocol tree
  - A valid protocol tree gives a rectangle cover
  - Theorem 8: protocol_gives_rectangle_cover
-/
import Mathlib
import AUY83.Rectangles

open Finset

namespace AUY83

/-! ## Boolean Formulas -/

/-- A **Boolean formula** over `n` variables. -/
inductive BoolFormula (n : ℕ) where
  | const (b : Bool) : BoolFormula n
  | var (i : Fin n) : BoolFormula n
  | neg (φ : BoolFormula n) : BoolFormula n
  | and (φ ψ : BoolFormula n) : BoolFormula n
  | or (φ ψ : BoolFormula n) : BoolFormula n

/-- Evaluate a Boolean formula on an assignment. -/
def BoolFormula.eval {n : ℕ} : BoolFormula n → Assignment n → Bool
  | .const b, _ => b
  | .var i, α => α i
  | .neg φ, α => !(φ.eval α)
  | .and φ ψ, α => (φ.eval α) && (ψ.eval α)
  | .or φ ψ, α => (φ.eval α) || (ψ.eval α)

/-- The **number of leaves** (size) of a Boolean formula. -/
def BoolFormula.numLeaves {n : ℕ} : BoolFormula n → ℕ
  | .const _ => 1
  | .var _ => 1
  | .neg φ => φ.numLeaves
  | .and φ ψ => φ.numLeaves + ψ.numLeaves
  | .or φ ψ => φ.numLeaves + ψ.numLeaves

/-- The set of variables appearing in a formula. -/
def BoolFormula.vars {n : ℕ} : BoolFormula n → Finset (Fin n)
  | .const _ => ∅
  | .var i => {i}
  | .neg φ => φ.vars
  | .and φ ψ => φ.vars ∪ ψ.vars
  | .or φ ψ => φ.vars ∪ ψ.vars

/-- A formula **computes** a Boolean function `f`. -/
def BoolFormula.computes {n : ℕ} (F : BoolFormula n) (f : BoolFun n) : Prop :=
  ∀ α : Assignment n, F.eval α = f α

/-- The **formula complexity** `L(f)` of a Boolean function `f`. -/
noncomputable def formulaSize {n : ℕ} (f : BoolFun n) : ℕ :=
  sInf {k : ℕ | ∃ F : BoolFormula n, F.computes f ∧ F.numLeaves = k}

/-- Helper: a literal for variable `i` matching value `b`. -/
def BoolFormula.literal {n : ℕ} (i : Fin n) (b : Bool) : BoolFormula n :=
  if b then .var i else .neg (.var i)

theorem BoolFormula.literal_eval {n : ℕ} (i : Fin n) (b : Bool) (α : Assignment n) :
    (BoolFormula.literal i b).eval α = (α i == b) := by
  unfold literal; split
  · subst_vars; simp [eval]
  · rename_i h; simp [eval]; cases α i <;> simp_all

/-! ## DNF Construction -/

/-- Build a conjunction (AND) of literals matching assignment `α` on variables in `vars`. -/
def BoolFormula.mintermAux {n : ℕ} (α : Assignment n) : List (Fin n) → BoolFormula n
  | [] => .const true
  | [i] => .literal i (α i)
  | i :: rest => .and (.literal i (α i)) (mintermAux α rest)

/-- A minterm: conjunction of all literals matching assignment `α`. -/
def BoolFormula.minterm {n : ℕ} (α : Assignment n) : BoolFormula n :=
  BoolFormula.mintermAux α (List.finRange n)

/-- Build a disjunction (OR) of a list of formulas. -/
def BoolFormula.disjunction {n : ℕ} : List (BoolFormula n) → BoolFormula n
  | [] => .const false
  | [φ] => φ
  | φ :: rest => .or φ (disjunction rest)

theorem BoolFormula.mintermAux_true {n : ℕ} (α : Assignment n)
    (vars : List (Fin n)) :
    (BoolFormula.mintermAux α vars).eval α = true := by
  induction vars with
  | nil => simp [mintermAux, eval]
  | cons i rest ih =>
    cases rest with
    | nil => simp [mintermAux, literal_eval]
    | cons j rest' =>
      simp [mintermAux, eval, literal_eval, ih]

theorem BoolFormula.mintermAux_false {n : ℕ} (α β : Assignment n)
    (vars : List (Fin n)) (hne : ∃ i ∈ vars, α i ≠ β i) :
    (BoolFormula.mintermAux α vars).eval β = false := by
  induction' vars with i vars ih generalizing α β;
  · grind;
  · cases vars <;> simp_all +decide [ BoolFormula.mintermAux ];
    · cases h : α i <;> cases h' : β i <;> simp_all +decide [ BoolFormula.literal, BoolFormula.eval ];
    · cases hα : α i <;> cases hβ : β i <;> simp_all +decide [ BoolFormula.literal, BoolFormula.eval ]

theorem BoolFormula.disjunction_eval {n : ℕ} (fs : List (BoolFormula n))
    (α : Assignment n) :
    (BoolFormula.disjunction fs).eval α = true ↔
    ∃ φ ∈ fs, φ.eval α = true := by
  induction' fs with f fs ih;
  · aesop;
  · cases fs <;> simp_all +decide;
    · rfl;
    · erw [ BoolFormula.eval ] at * ; aesop;
      all_goals assumption

/-
Every Boolean function has a formula computing it.
    Proof: DNF construction — disjunction of minterms for all satisfying assignments.
-/
theorem exists_formula (n : ℕ) (f : BoolFun n) :
    ∃ F : BoolFormula n, F.computes f := by
  -- Construct the DNF formula. Let trueAssigns be the list of all α with f(α) = true (from Finset.univ.filter).
  set trueAssigns := Finset.univ.filter (fun α : Assignment n => f α = true);
  -- Build the DNF formula as the disjunction of minterms for all true assignments.
  use BoolFormula.disjunction (trueAssigns.toList.map BoolFormula.minterm);
  intro α;
  by_cases h : f α <;> simp +decide [ h, BoolFormula.disjunction_eval ];
  · exact ⟨ α, Finset.mem_filter.mpr ⟨ Finset.mem_univ _, h ⟩, BoolFormula.mintermAux_true α _ ⟩;
  · have h_minterm_false : ∀ β ∈ trueAssigns.toList, (BoolFormula.minterm β).eval α = false := by
      intros β hβ
      have h_diff : ∃ i : Fin n, β i ≠ α i := by
        exact not_forall.mp fun h' => h <| by simpa [ show β = α from funext h' ] using Finset.mem_filter.mp ( Finset.mem_toList.mp hβ ) |>.2;
      apply BoolFormula.mintermAux_false;
      exact ⟨ h_diff.choose, List.mem_finRange _, h_diff.choose_spec ⟩;
    grind +suggestions

/-! ## Gate Classification (for Protocol Construction) -/

def BoolFormula.isLeftDetermined {n : ℕ} (F : BoolFormula n)
    (S : VarPartition n) : Prop :=
  F.vars ⊆ S.left

def BoolFormula.isRightDetermined {n : ℕ} (F : BoolFormula n)
    (S : VarPartition n) : Prop :=
  F.vars ⊆ S.right

def BoolFormula.isMixed {n : ℕ} (F : BoolFormula n) (S : VarPartition n) : Prop :=
  ¬F.isLeftDetermined S ∧ ¬F.isRightDetermined S

instance {n : ℕ} (F : BoolFormula n) (S : VarPartition n) :
    Decidable (F.isLeftDetermined S) :=
  inferInstanceAs (Decidable (F.vars ⊆ S.left))

instance {n : ℕ} (F : BoolFormula n) (S : VarPartition n) :
    Decidable (F.isRightDetermined S) :=
  inferInstanceAs (Decidable (F.vars ⊆ S.right))

/-! ## Protocol Tree Helpers -/

/-- Flip all leaf values in a protocol tree (for negation). -/
def ProtocolTree.flipValues {n : ℕ} : ProtocolTree n → ProtocolTree n
  | .leaf v r => .leaf (!v) r
  | .leftSend l r => .leftSend l.flipValues r.flipValues
  | .rightSend l r => .rightSend l.flipValues r.flipValues

/-- Intersection of two rectangles. -/
def Rectangle.inter {n : ℕ} (r1 r2 : Rectangle n) : Rectangle n :=
  ⟨r1.rowSet ∩ r2.rowSet, r1.colSet ∩ r2.colSet⟩

/-- Restrict all leaf rectangles in a protocol tree to an intersection with `r`. -/
def ProtocolTree.restrictRect {n : ℕ} (t : ProtocolTree n)
    (r : Rectangle n) : ProtocolTree n :=
  match t with
  | .leaf v rect => .leaf v (rect.inter r)
  | .leftSend l r' => .leftSend (l.restrictRect r) (r'.restrictRect r)
  | .rightSend l r' => .rightSend (l.restrictRect r) (r'.restrictRect r)

/-- Compose two protocol trees for AND: replace each 1-leaf of `t1` with `t2`
    (restricted to the 1-leaf's rectangle). 0-leaves of `t1` stay as 0-leaves. -/
def ProtocolTree.andCompose {n : ℕ} (t1 t2 : ProtocolTree n) : ProtocolTree n :=
  match t1 with
  | .leaf true r => t2.restrictRect r
  | .leaf false r => .leaf false r
  | .leftSend l r => .leftSend (l.andCompose t2) (r.andCompose t2)
  | .rightSend l r => .rightSend (l.andCompose t2) (r.andCompose t2)

/-- Compose two protocol trees for OR: replace each 0-leaf of `t1` with `t2`
    (restricted to the 0-leaf's rectangle). 1-leaves of `t1` stay as 1-leaves. -/
def ProtocolTree.orCompose {n : ℕ} (t1 t2 : ProtocolTree n) : ProtocolTree n :=
  match t1 with
  | .leaf true r => .leaf true r
  | .leaf false r => t2.restrictRect r
  | .leftSend l r => .leftSend (l.orCompose t2) (r.orCompose t2)
  | .rightSend l r => .rightSend (l.orCompose t2) (r.orCompose t2)

/-! ## Protocol Tree from Formula -/

/-- Construct a protocol tree from a Boolean formula and a variable partition.
    - Constants become a single leaf.
    - Variables become a leftSend/rightSend with two leaves.
    - Negation flips leaf values.
    - AND/OR use tree composition. -/
noncomputable def formulaToProtocol {n : ℕ} (F : BoolFormula n)
    (S : VarPartition n) : ProtocolTree n :=
  match F with
  | .const b => .leaf b ⟨Finset.univ, Finset.univ⟩
  | .var i =>
    if i ∈ S.left then
      .leftSend
        (.leaf true ⟨Finset.univ.filter (fun α => α i = true), Finset.univ⟩)
        (.leaf false ⟨Finset.univ.filter (fun α => α i = false), Finset.univ⟩)
    else
      .rightSend
        (.leaf true ⟨Finset.univ, Finset.univ.filter (fun α => α i = true)⟩)
        (.leaf false ⟨Finset.univ, Finset.univ.filter (fun α => α i = false)⟩)
  | .neg φ => (formulaToProtocol φ S).flipValues
  | .and φ ψ => (formulaToProtocol φ S).andCompose (formulaToProtocol ψ S)
  | .or φ ψ => (formulaToProtocol φ S).orCompose (formulaToProtocol ψ S)

/-! ## Validity Helper Lemmas -/

/-
flipValues preserves leaves structure: leaves of flipValues are the flipped leaves.
-/
theorem ProtocolTree.flipValues_leaves {n : ℕ} (T : ProtocolTree n) :
    T.flipValues.leaves = T.leaves.map (fun p => (!p.1, p.2)) := by
  induction T <;> simp_all +decide [ flipValues ];
  · aesop;
  · rename_i l r hl hr; simp_all +decide [ ProtocolTree.leaves ] ;
  · simp_all +decide [ ProtocolTree.leaves ]

/-
flipValues produces a valid protocol tree for the negated function.
-/
theorem ProtocolTree.flipValues_valid {n : ℕ} (T : ProtocolTree n)
    (g : BoolFun n) (S : VarPartition n) (hT : T.IsValid g S) :
    T.flipValues.IsValid (fun α => !g α) S := by
  constructor;
  · rw [ProtocolTree.flipValues_leaves];
    simp +zetaDelta at *;
    constructor <;> intro b hb αL hαL αR hαR <;> have := hT.1 ( true, b ) <;> have := hT.1 ( false, b ) <;> simp_all +decide [ commMatrixEntry ];
  · have := hT.2;
    intro αL αR; obtain ⟨ p, hp₁, hp₂, hp₃ ⟩ := this αL αR; use ( !p.1, p.2 ) ; simp_all +decide [ ProtocolTree.flipValues_leaves ] ;

/-
restrictRect preserves leaves structure.
-/
theorem ProtocolTree.restrictRect_leaves {n : ℕ} (T : ProtocolTree n)
    (r : Rectangle n) :
    (T.restrictRect r).leaves = T.leaves.map (fun p => (p.1, p.2.inter r)) := by
  induction' T with T hT generalizing r;
  · rfl;
  · simp_all +decide [ ProtocolTree.leaves, ProtocolTree.restrictRect ];
  · unfold ProtocolTree.leaves;
    unfold ProtocolTree.restrictRect; aesop;

/-
andCompose produces a valid tree for AND of two functions.
-/
set_option maxHeartbeats 600000 in
theorem ProtocolTree.andCompose_valid {n : ℕ}
    (T₁ T₂ : ProtocolTree n) (g₁ g₂ : BoolFun n) (S : VarPartition n)
    (hT₁ : T₁.IsValid g₁ S) (hT₂ : T₂.IsValid g₂ S) :
    (T₁.andCompose T₂).IsValid (fun α => g₁ α && g₂ α) S := by
  unfold ProtocolTree.IsValid at *;
  constructor;
  · intro p hp αL hαL αR hαR
    obtain ⟨p₁, hp₁, hp₂⟩ : ∃ p₁ ∈ T₁.leaves, p ∈ (if p₁.1 then (T₂.restrictRect p₁.2).leaves else [(false, p₁.2)]).map (fun p => (p.1, p.2)) := by
      have h_leaves : ∀ t : ProtocolTree n, ∀ p ∈ (t.andCompose T₂).leaves, ∃ p₁ ∈ t.leaves, p ∈ (if p₁.1 then (T₂.restrictRect p₁.2).leaves else [(false, p₁.2)]).map (fun p => (p.1, p.2)) := by
        intro t;
        induction' t with t₁ t₂ ih₁ ih₂;
        · cases t₁ <;> simp +decide [ ProtocolTree.andCompose ];
          · simp +decide [ ProtocolTree.leaves ];
          · constructor <;> intro b hb <;> simp_all +decide [ ProtocolTree.leaves ];
        · simp +decide [ ProtocolTree.andCompose ];
          simp +decide [ ProtocolTree.leaves ];
          grind;
        · simp +decide [ ProtocolTree.andCompose ];
          simp +decide [ ProtocolTree.leaves ];
          grind;
      exact h_leaves T₁ p hp;
    split_ifs at hp₂ <;> simp_all +decide [ ProtocolTree.restrictRect_leaves ];
    · rcases hp₂ with ( ⟨ b, hb₁, rfl ⟩ | ⟨ b, hb₁, rfl ⟩ ) <;> simp_all +decide [ Rectangle.inter ];
      · unfold commMatrixEntry; aesop;
      · unfold commMatrixEntry at *; aesop;
    · have := hT₁.1.1 p₁.2 ( by aesop ) αL hαL αR hαR; simp_all +decide [ commMatrixEntry ] ;
  · intro αL αR
    obtain ⟨p₁, hp₁⟩ := hT₁.right αL αR
    obtain ⟨p₂, hp₂⟩ := hT₂.right αL αR
    by_cases h : p₁.1 = true;
    · have h_andCompose_leaves : (T₁.andCompose T₂).leaves = List.flatMap (fun p => if p.1 = true then (T₂.restrictRect p.2).leaves else [(false, p.2)]) T₁.leaves := by
        have h_andCompose_leaves : ∀ (T₁ : ProtocolTree n) (T₂ : ProtocolTree n), (T₁.andCompose T₂).leaves = List.flatMap (fun p => if p.1 = true then (T₂.restrictRect p.2).leaves else [(false, p.2)]) T₁.leaves := by
          intros T₁ T₂
          induction' T₁ with T₁_left T₁_right T₁_leftSend T₁_rightSend T₁_neg T₁_and T₁_or T₁_const T₁_var generalizing T₂;
          · cases T₁_left <;> simp +decide [ ProtocolTree.andCompose ];
            · simp +decide [ ProtocolTree.leaves ];
            · simp [ProtocolTree.leaves];
          · simp [ProtocolTree.andCompose];
            simp [ProtocolTree.leaves, T₁_neg, T₁_and];
          · simp +decide [ *, ProtocolTree.andCompose, ProtocolTree.leaves ];
        apply h_andCompose_leaves;
      have h_restrictRect_leaves : (T₂.restrictRect p₁.2).leaves = List.map (fun p => (p.1, p.2.inter p₁.2)) T₂.leaves := by
        grind +suggestions;
      use (p₂.1, p₂.2.inter p₁.2);
      grind +locals;
    · use (false, p₁.2);
      have h_andCompose : ∀ (T₁ T₂ : ProtocolTree n), (T₁.andCompose T₂).leaves = T₁.leaves.flatMap (fun p => if p.1 = true then (T₂.restrictRect p.2).leaves else [(false, p.2)]) := by
        intros T₁ T₂; induction' T₁ with T₁ ih generalizing T₂; all_goals generalize_proofs at *;
        · cases T₁ <;> simp +decide [ ProtocolTree.andCompose ];
          · simp +decide [ ProtocolTree.leaves ];
          · simp +decide [ ProtocolTree.leaves ];
        · rename_i left right ih_left ih_right;
          exact show (left.andCompose T₂).leaves ++ (right.andCompose T₂).leaves = List.flatMap (fun p => if p.1 = true then (T₂.restrictRect p.2).leaves else [(false, p.2)]) (left.leaves ++ right.leaves) from by rw [ ih_left, ih_right, List.flatMap_append ] ;
        · simp +decide [ *, ProtocolTree.andCompose ];
          simp +decide [ *, ProtocolTree.leaves ];
      grind

/- orCompose produces a valid tree for OR of two functions. -/
set_option maxHeartbeats 400000 in
theorem ProtocolTree.orCompose_valid {n : ℕ}
    (T₁ T₂ : ProtocolTree n) (g₁ g₂ : BoolFun n) (S : VarPartition n)
    (hT₁ : T₁.IsValid g₁ S) (hT₂ : T₂.IsValid g₂ S) :
    (T₁.orCompose T₂).IsValid (fun α => g₁ α || g₂ α) S := by
  have h_orCompose_leaves : ∀ (T₁ T₂ : ProtocolTree n), (T₁.orCompose T₂).leaves = T₁.leaves.flatMap (fun p => if p.1 then [(true, p.2)] else (T₂.restrictRect p.2).leaves) := by
    intros T₁ T₂
    induction' T₁ with T₁ hT₁ generalizing T₂;
    · cases T₁ <;> simp +decide [ ProtocolTree.orCompose, ProtocolTree.leaves ];
    · simp_all +decide [ ProtocolTree.orCompose, ProtocolTree.leaves ];
    · simp_all +decide [ ProtocolTree.orCompose, ProtocolTree.leaves ];
  constructor <;> intro αL αR <;> simp_all +decide [ ProtocolTree.IsValid ];
  · rcases αR with ( ⟨ b, hb₁, hb₂ ⟩ | ⟨ b, hb₁, rfl ⟩ ) <;> simp_all +decide [ commMatrixEntry ];
    · rcases αL with ⟨ b, hb₁, hb₂ ⟩ ; simp_all +decide [ ProtocolTree.restrictRect_leaves ] ;
      grind +locals;
    · exact fun αL hαL αR hαR => Or.inl ( hT₁.1.2 _ hb₁ _ hαL _ hαR );
  · rcases hT₁.2 αL αR with ( ⟨ b, hb₁, hb₂, hb₃ ⟩ | ⟨ b, hb₁, hb₂, hb₃ ⟩ ) <;> simp_all +decide [ ProtocolTree.restrictRect_leaves ];
    · rcases hT₂.2 αL αR with ( ⟨ c, hc₁, hc₂, hc₃ ⟩ | ⟨ c, hc₁, hc₂, hc₃ ⟩ ) <;> simp_all +decide [ Rectangle.inter ];
      · exact Or.inl ⟨ b, hb₁, c, hc₁, ⟨ hc₂, hb₂ ⟩, hc₃, hb₃ ⟩;
      · exact Or.inr ⟨ _, Or.inl ⟨ b, hb₁, c, hc₁, rfl ⟩, by aesop ⟩;
    · exact Or.inr ⟨ b, Or.inr hb₁, hb₂, hb₃ ⟩

/-
The protocol tree constructed from a formula is valid for the function
computed by the formula. Uses the helper lemmas above.
-/
set_option maxHeartbeats 800000 in
theorem formulaToProtocol_valid {n : ℕ} (F : BoolFormula n)
    (f : BoolFun n) (S : VarPartition n) (hF : F.computes f) :
    (formulaToProtocol F S).IsValid f S := by
  induction' F with i φ ψ ih1 ih2 generalizing f S;
  · unfold ProtocolTree.IsValid;
    cases i <;> simp_all +decide [ BoolFormula.computes ];
    · constructor;
      · constructor <;> intros <;> simp_all +decide [ ← hF, commMatrixEntry ];
        · rfl;
        · contradiction;
      · exact fun αL αR => Or.inl ⟨ ⟨ Finset.univ, Finset.univ ⟩, by tauto, Finset.mem_univ _, Finset.mem_univ _ ⟩;
    · unfold formulaToProtocol; simp +decide [ commMatrixEntry ] ;
      simp +decide [ ← hF, ProtocolTree.leaves ];
      exact fun αL αR => (fun {b} => Bool.eq_false_imp_eq_true.mp) (congrFun rfl)
  · unfold formulaToProtocol; by_cases h : φ ∈ S.left <;> simp_all +decide [ BoolFormula.computes ] ;
    · constructor <;> intro α <;> simp_all +decide [ BoolFormula.eval ];
      · simp_all +decide [ ProtocolTree.leaves ];
        rintro ( rfl | rfl ) αL hαL αR hαR <;> simp_all +decide [ commMatrixEntry ];
        · rw [ ← hF, combineAssign ] ; aesop;
        · rw [ ← hF, combineAssign ] ; aesop;
      · intro αR; by_cases h : f α = true <;> simp_all +decide [ ProtocolTree.leaves ] ;
    · constructor;
      · rintro p hp αL hαL αR hαR; fin_cases hp <;> simp_all +decide [ commMatrixEntry ] ;
        · rw [ ← hF, BoolFormula.eval ];
          unfold combineAssign; aesop;
        · rw [ ← hF, BoolFormula.eval ];
          unfold combineAssign; aesop;
      · intro αL αR; by_cases h : αR φ <;> simp +decide;
        · exact Or.inr ⟨ ⟨ Finset.univ, Finset.filter ( fun α => α φ = true ) Finset.univ ⟩, by simp +decide [ ProtocolTree.leaves ], Finset.mem_univ _, Finset.mem_filter.mpr ⟨ Finset.mem_univ _, h ⟩ ⟩;
        · exact Or.inl ⟨ ⟨ Finset.univ, Finset.univ.filter fun α => α φ = false ⟩, by simp +decide [ ProtocolTree.leaves ] ; aesop ⟩;
  · convert ProtocolTree.flipValues_valid ( formulaToProtocol ψ S ) ( fun α => ψ.eval α ) S ( ih1 ( fun α => ψ.eval α ) S ( fun α => rfl ) ) using 1;
    exact funext fun α => hF α ▸ rfl;
  · rename_i h₁ h₂;
    convert ProtocolTree.andCompose_valid _ _ _ _ _ ( h₁ _ _ _ ) ( h₂ _ _ _ ) using 1;
    rotate_left;
    exact fun α => ih2.eval α;
    exact fun α => rfl;
    exact fun α => ( ‹BoolFormula n›.eval α );
    · exact fun α => rfl;
    · exact funext fun α => hF α ▸ rfl;
  · rename_i φ ψ hφ hψ;
    convert ProtocolTree.orCompose_valid ( formulaToProtocol φ S ) ( formulaToProtocol ψ S ) ( fun α => φ.eval α ) ( fun α => ψ.eval α ) S ( hφ _ _ _ ) ( hψ _ _ _ ) using 1;
    · exact funext fun α => hF α ▸ rfl;
    · exact fun α => rfl;
    · exact fun α => rfl

/-! ## Theorem 8: Nondeterministic Protocol Complexity -/

/-
**Theorem 8**: Any valid protocol tree gives a rectangle cover.
    The 1-leaf rectangles of a valid protocol tree form a `RectangleCover`,
    and the number of 1-leaves equals the cover size.
-/
theorem protocol_gives_rectangle_cover {n : ℕ} (f : BoolFun n)
    (S : VarPartition n) (T : ProtocolTree n) (hT : T.IsValid f S) :
    ∃ C : RectangleCover n f S, C.rects.card ≤ T.numOneLeaves :=
  ⟨⟨T.oneLeafRects.toFinset,
    fun R hR => T.oneLeafRects_isOne f S hT R (List.mem_toFinset.mp hR),
    fun αL αR h => by
      obtain ⟨R, hR, hc⟩ := T.oneLeafRects_cover f S hT αL αR h
      exact ⟨R, List.mem_toFinset.mpr hR, hc⟩⟩,
   (List.toFinset_card_le _).trans (T.oneLeafRects_length ▸ le_refl _)⟩

end AUY83
