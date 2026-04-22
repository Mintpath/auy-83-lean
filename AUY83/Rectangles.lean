/-
  Copyright (c) 2026 Joe Gallagher / Mintpath LLC.
  Released under MIT license as described in the file LICENSE.
  Authors: Joe Gallagher

  Formalization of combinatorial rectangles, rectangle covers, and the
  protocol partition number from Section IV of AUY83.

  A key concept: each leaf of a nondeterministic protocol tree defines a
  combinatorial rectangle in the communication matrix.
-/
import AUY83.Basic

open Finset

namespace AUY83

/-! ## Combinatorial Rectangles -/

/-- A **combinatorial rectangle** in the communication matrix `M(f, S)`.
    A rectangle is a Cartesian product `R_L × R_R` where `R_L` is a set of
    left-side assignments and `R_R` is a set of right-side assignments.
    In the communication matrix, this corresponds to a submatrix. -/
structure Rectangle (n : ℕ) where
  /-- The set of left-side (row) assignments. -/
  rowSet : Finset (Assignment n)
  /-- The set of right-side (column) assignments. -/
  colSet : Finset (Assignment n)
  deriving DecidableEq

/-- A rectangle is **nonempty** if both its row and column sets are nonempty. -/
def Rectangle.Nonempty {n : ℕ} (R : Rectangle n) : Prop :=
  R.rowSet.Nonempty ∧ R.colSet.Nonempty

/-- A rectangle is **monochromatic** for function `f` with partition `S` if
    all entries in the rectangle have the same value. -/
def Rectangle.IsMonochromatic {n : ℕ} (R : Rectangle n) (f : BoolFun n)
    (S : VarPartition n) (b : Bool) : Prop :=
  ∀ αL ∈ R.rowSet, ∀ αR ∈ R.colSet, commMatrixEntry f S αL αR = b

/-- A rectangle is a **monochromatic 1-rectangle** if all its entries are `true`. -/
def Rectangle.IsOne {n : ℕ} (R : Rectangle n) (f : BoolFun n)
    (S : VarPartition n) : Prop :=
  R.IsMonochromatic f S true

/-- A rectangle is a **monochromatic 0-rectangle** if all its entries are `false`. -/
def Rectangle.IsZero {n : ℕ} (R : Rectangle n) (f : BoolFun n)
    (S : VarPartition n) : Prop :=
  R.IsMonochromatic f S false

/-- An assignment pair `(αL, αR)` is a **1-entry** of the communication matrix. -/
def isOneEntry {n : ℕ} (f : BoolFun n) (S : VarPartition n)
    (αL αR : Assignment n) : Prop :=
  commMatrixEntry f S αL αR = true

/-- An assignment pair `(αL, αR)` is **covered** by a rectangle `R`. -/
def Rectangle.covers {n : ℕ} (R : Rectangle n) (αL αR : Assignment n) : Prop :=
  αL ∈ R.rowSet ∧ αR ∈ R.colSet

/-! ## Rectangle Covers -/

/-- A **rectangle cover** (of the 1-entries) is a collection of monochromatic
    1-rectangles whose union covers all 1-entries of the communication matrix. -/
structure RectangleCover (n : ℕ) (f : BoolFun n) (S : VarPartition n) where
  /-- The collection of rectangles. -/
  rects : Finset (Rectangle n)
  /-- Every rectangle in the cover is a monochromatic 1-rectangle. -/
  all_one : ∀ R ∈ rects, R.IsOne f S
  /-- Every 1-entry is covered by some rectangle in the cover. -/
  covers_all : ∀ αL αR : Assignment n,
    isOneEntry f S αL αR →
    ∃ R ∈ rects, R.covers αL αR

/-- The **protocol partition number** `pp₁(f, S)`: the minimum number of
    monochromatic 1-rectangles needed to cover all 1-entries of the
    communication matrix `M(f, S)`.
    This is the key quantity that lower-bounds formula complexity. -/
noncomputable def pp₁ {n : ℕ} (f : BoolFun n) (S : VarPartition n) : ℕ :=
  sInf {k : ℕ | ∃ C : RectangleCover n f S, C.rects.card = k}

/-! ## Protocol Trees -/

/-- A **nondeterministic protocol tree** for a Boolean function `f` with
    variable partition `S`. At each internal node, either the left player
    or the right player sends a bit; leaves are labeled with output values.
    This is equivalent to a sequence of rectangle covers of the communication
    matrix. -/
inductive ProtocolTree (n : ℕ) where
  /-- A leaf labeled with a Boolean value and a rectangle representing the
      set of inputs that reach this leaf. -/
  | leaf (val : Bool) (rect : Rectangle n) : ProtocolTree n
  /-- An internal node where the left player sends a bit, splitting into
      two subtrees based on the bit sent. -/
  | leftSend (left right : ProtocolTree n) : ProtocolTree n
  /-- An internal node where the right player sends a bit, splitting into
      two subtrees based on the bit sent. -/
  | rightSend (left right : ProtocolTree n) : ProtocolTree n

/-- The number of leaves in a protocol tree. -/
def ProtocolTree.numLeaves {n : ℕ} : ProtocolTree n → ℕ
  | .leaf _ _ => 1
  | .leftSend l r => l.numLeaves + r.numLeaves
  | .rightSend l r => l.numLeaves + r.numLeaves

/-- The number of 1-leaves in a protocol tree. -/
def ProtocolTree.numOneLeaves {n : ℕ} : ProtocolTree n → ℕ
  | .leaf true _ => 1
  | .leaf false _ => 0
  | .leftSend l r => l.numOneLeaves + r.numOneLeaves
  | .rightSend l r => l.numOneLeaves + r.numOneLeaves

/-- Collect all leaf rectangles from a protocol tree, tagged with their value. -/
def ProtocolTree.leaves {n : ℕ} : ProtocolTree n → List (Bool × Rectangle n)
  | .leaf v r => [(v, r)]
  | .leftSend l r => l.leaves ++ r.leaves
  | .rightSend l r => l.leaves ++ r.leaves

/-- Collect only the 1-leaf rectangles from a protocol tree. -/
def ProtocolTree.oneLeafRects {n : ℕ} : ProtocolTree n → List (Rectangle n)
  | .leaf true r => [r]
  | .leaf false _ => []
  | .leftSend l r => l.oneLeafRects ++ r.oneLeafRects
  | .rightSend l r => l.oneLeafRects ++ r.oneLeafRects

/-- A protocol tree is **valid** for function `f` with partition `S` if:
    1. Every 1-leaf rectangle is a monochromatic 1-rectangle for `f`.
    2. Every 0-leaf rectangle is a monochromatic 0-rectangle for `f`.
    3. The leaf rectangles cover all entries of the communication matrix. -/
def ProtocolTree.IsValid {n : ℕ} (T : ProtocolTree n) (f : BoolFun n)
    (S : VarPartition n) : Prop :=
  -- Every leaf is monochromatic with its labeled value
  (∀ p ∈ T.leaves, ∀ αL ∈ p.2.rowSet, ∀ αR ∈ p.2.colSet,
    commMatrixEntry f S αL αR = p.1) ∧
  -- The leaf rectangles cover all entries
  (∀ αL αR : Assignment n,
    ∃ p ∈ T.leaves, αL ∈ p.2.rowSet ∧ αR ∈ p.2.colSet)

/-- **Rectangle property**: each leaf of a valid protocol tree is monochromatic
    with its labeled value. -/
theorem protocol_leaf_is_rectangle {n : ℕ} (T : ProtocolTree n)
    (f : BoolFun n) (S : VarPartition n) (hT : T.IsValid f S) :
    ∀ p ∈ T.leaves, p.2.IsMonochromatic f S p.1 := by
  intro p hp αL hαL αR hαR
  exact hT.1 p hp αL hαL αR hαR

/-
The length of `oneLeafRects` equals `numOneLeaves`.
-/
theorem ProtocolTree.oneLeafRects_length {n : ℕ} (T : ProtocolTree n) :
    T.oneLeafRects.length = T.numOneLeaves := by
  induction' T with l r ihl ihr;
  · cases l <;> rfl;
  · erw [ List.length_append, ProtocolTree.numOneLeaves ] ; aesop;
  · simp_all! +arith +decide

/-
Every rectangle in `oneLeafRects` is a 1-rectangle when the tree is valid.
-/
theorem ProtocolTree.oneLeafRects_isOne {n : ℕ} (T : ProtocolTree n)
    (f : BoolFun n) (S : VarPartition n) (hT : T.IsValid f S)
    (R : Rectangle n) (hR : R ∈ T.oneLeafRects) :
    R.IsOne f S := by
  have h_valid_leaves : ∀ {T : ProtocolTree n}, ∀ R ∈ T.oneLeafRects, (true, R) ∈ T.leaves := by
    intros T R hR
    induction' T with l r ihl ihr <;> simp_all +decide [ProtocolTree.oneLeafRects, ProtocolTree.leaves]
    · cases l <;> simp_all +decide [ProtocolTree.oneLeafRects]
    · grind
    · grind
  have hMono : (true, R).2.IsMonochromatic f S (true, R).1 :=
    protocol_leaf_is_rectangle T f S hT (true, R) (h_valid_leaves R hR)
  simpa using hMono

/-
Every 1-entry is covered by some rectangle in `oneLeafRects` when the tree is valid.
-/
theorem ProtocolTree.oneLeafRects_cover {n : ℕ} (T : ProtocolTree n)
    (f : BoolFun n) (S : VarPartition n) (hT : T.IsValid f S)
    (αL αR : Assignment n) (h1 : isOneEntry f S αL αR) :
    ∃ R ∈ T.oneLeafRects, R.covers αL αR := by
  -- By definition of `IsValid`, we know that every assignment is covered by some leaf.
  have h_covered_by_leaf : ∃ p ∈ T.leaves, αL ∈ p.2.rowSet ∧ αR ∈ p.2.colSet ∧ p.1 = true := by
    obtain ⟨ p, hp ⟩ := hT.2 αL αR;
    exact ⟨ p, hp.1, hp.2.1, hp.2.2, by have := hT.1 p hp.1 αL hp.2.1 αR hp.2.2; aesop ⟩;
  obtain ⟨p, hp_leaf, hp_cover, hp_true⟩ := h_covered_by_leaf
  have h_oneLeafRects : p.2 ∈ T.oneLeafRects := by
    have h_oneLeafRects : ∀ T : ProtocolTree n, ∀ p ∈ T.leaves, p.1 = true → p.2 ∈ T.oneLeafRects := by
      intros T p hp hp_true;
      induction T <;> simp_all +decide [ ProtocolTree.leaves, ProtocolTree.oneLeafRects ];
      · grind;
      · grind;
    exact h_oneLeafRects T p hp_leaf hp_true.2;
  exact ⟨ p.2, h_oneLeafRects, hp_cover, hp_true.1 ⟩

/-
The number of 1-leaves in any valid protocol tree is at least `pp₁(f, S)`.
-/
theorem pp₁_le_numOneLeaves {n : ℕ} (f : BoolFun n) (S : VarPartition n)
    (T : ProtocolTree n) (hT : T.IsValid f S) :
    pp₁ f S ≤ T.numOneLeaves := by
  have hC : ∃ C : RectangleCover n f S, C.rects.card ≤ T.numOneLeaves :=
    ⟨⟨T.oneLeafRects.toFinset,
      fun R hR => T.oneLeafRects_isOne f S hT R (List.mem_toFinset.mp hR),
      fun αL αR h => by
        obtain ⟨R, hR, hc⟩ := T.oneLeafRects_cover f S hT αL αR h
        exact ⟨R, List.mem_toFinset.mpr hR, hc⟩⟩,
     (List.toFinset_card_le _).trans (T.oneLeafRects_length ▸ le_refl _)⟩
  obtain ⟨C, hC⟩ := hC
  exact le_trans (Nat.sInf_le ⟨C, rfl⟩) hC

/-! ## Restriction Monotonicity (Section V) -/

/-
**Restriction monotonicity**: If the communication matrix of `f'` with `S'`
    is a submatrix of the communication matrix of `f` with `S` (via embeddings
    `embedL` and `embedR`), then `pp₁(f', S') ≤ pp₁(f, S)`.
    Any rectangle cover of `f` can be pulled back to a cover of `f'`.
-/
theorem pp₁_restriction_monotone {n n' : ℕ}
    (f : BoolFun n) (S : VarPartition n)
    (f' : BoolFun n') (S' : VarPartition n')
    (embedL : Assignment n' → Assignment n)
    (embedR : Assignment n' → Assignment n)
    (hEmbed : ∀ αL αR, commMatrixEntry f' S' αL αR =
      commMatrixEntry f S (embedL αL) (embedR αR))
    : pp₁ f' S' ≤ pp₁ f S := by
  by_contra h_contra;
  -- Let's choose any rectangle cover $C$ of $f$ with $S$ that has cardinality $pp₁(f, S)$.
  obtain ⟨C, hC⟩ : ∃ C : RectangleCover n f S, C.rects.card = pp₁ f S := by
    have := Nat.sInf_mem ( show { k : ℕ | ∃ C : RectangleCover n f S, C.rects.card = k }.Nonempty from ?_ ) ; aesop;
    refine' ⟨ _, ⟨ _, rfl ⟩ ⟩;
    use Finset.image (fun (p : Assignment n × Assignment n) => Rectangle.mk {p.1} {p.2}) (Finset.filter (fun (p : Assignment n × Assignment n) => commMatrixEntry f S p.1 p.2 = true) (Finset.univ : Finset (Assignment n × Assignment n)));
    · grind +locals;
    · unfold Rectangle.covers; aesop;
  refine h_contra <| le_trans ( csInf_le ?_ ⟨ ?_, rfl ⟩ ) ?_;
  exact ⟨ 0, fun k hk => Nat.zero_le _ ⟩;
  refine' ⟨ C.rects.image fun R => ⟨ Finset.univ.filter fun αL => embedL αL ∈ R.rowSet, Finset.univ.filter fun αR => embedR αR ∈ R.colSet ⟩, _, _ ⟩;
  all_goals norm_num [ isOneEntry, Rectangle.covers ];
  · intro R hR αL hαL αR hαR; have := C.all_one R hR; aesop;
  · intro αL αR hα; have := C.covers_all ( embedL αL ) ( embedR αR ) ; aesop;
  · exact le_trans ( Finset.card_image_le ) hC.le

end AUY83
