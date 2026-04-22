/-
  Copyright (c) 2026 Joe Gallagher / Mintpath LLC.
  Released under MIT license as described in the file LICENSE.
  Authors: Joe Gallagher

  Helper lemmas for GF(2) inner product counting and rectangle bounds.
  Used in the proof of Theorem 11 (strong form) in LowerBounds.lean.
-/
import Mathlib

open Finset

namespace AUY83

/-! ## GF(2) Inner Product on Bool Vectors -/

/-- The GF(2) inner product of two k-bit Boolean vectors:
    XOR of (x_i AND y_i) for i = 0, ..., k-1. -/
def gf2IP (k : ℕ) (x y : Fin k → Bool) : Bool :=
  (List.finRange k).foldl (fun acc i => xor acc (x i && y i)) false

/-! ## Counting 1-entries of GF(2) inner product -/

/-- The set of pairs (x, y) in {0,1}^k × {0,1}^k with x · y = 1 (mod 2). -/
def gf2OnePairs (k : ℕ) : Finset ((Fin k → Bool) × (Fin k → Bool)) :=
  Finset.univ.filter (fun p => gf2IP k p.1 p.2 = true)

/-- The number of pairs (x,y) with GF(2) inner product = 1 is (2^k - 1) * 2^(k-1). -/
theorem gf2_ones_count (k : ℕ) (hk : 0 < k) :
    (gf2OnePairs k).card = (2 ^ k - 1) * 2 ^ (k - 1) := by
  have h_card_y : ∀ x : Fin k → Bool, x ≠ 0 → Finset.card (Finset.filter (fun y => gf2IP k x y = true) (Finset.univ : Finset (Fin k → Bool))) = 2^(k-1) := by
    intro x hx_ne_zero
    have h_card_y_aux : Finset.card (Finset.filter (fun y => gf2IP k x y = true) (Finset.univ : Finset (Fin k → Bool))) = Finset.card (Finset.filter (fun y => gf2IP k x y = false) (Finset.univ : Finset (Fin k → Bool))) := by
      obtain ⟨i, hi⟩ : ∃ i : Fin k, x i = true := by
        contrapose! hx_ne_zero; aesop;
      set f : (Fin k → Bool) → (Fin k → Bool) := fun y => fun j => if j = i then !y j else y j;
      have hf_bij : Function.Bijective f := by
        exact ⟨ fun y₁ y₂ h => by ext j; replace h := congr_fun h j; aesop, fun y => ⟨ f y, by ext j; aesop ⟩ ⟩;
      have hf_inv : ∀ y : Fin k → Bool, gf2IP k x (f y) = !gf2IP k x y := by
        intro y
        simp [f, gf2IP];
        have h_foldl : ∀ (l : List (Fin k)), List.foldl (fun acc j => acc ^^ x j && if j = i then !y j else y j) false l = !List.foldl (fun acc j => acc ^^ x j && y j) false l ↔ (List.countP (fun j => j = i) l) % 2 = 1 := by
          intro l; induction' l using List.reverseRecOn with l ih <;> simp_all +decide [ List.countP_cons ] ;
          grind +ring;
        simp_all +decide [ List.countP_eq_length_filter ];
        rw [ List.filter_eq ] ; aesop;
      rw [ Finset.card_filter, Finset.card_filter ];
      conv_rhs => rw [ ← Equiv.sum_comp ( Equiv.ofBijective f hf_bij ) ] ;
      exact Finset.sum_congr rfl fun y hy => by specialize hf_inv y; aesop;
    have h_card_y_aux2 : Finset.card (Finset.filter (fun y => gf2IP k x y = true) (Finset.univ : Finset (Fin k → Bool))) + Finset.card (Finset.filter (fun y => gf2IP k x y = false) (Finset.univ : Finset (Fin k → Bool))) = 2^k := by
      rw [ Finset.card_filter, Finset.card_filter ];
      rw [ ← Finset.sum_add_distrib, Finset.sum_congr rfl fun _ _ => by aesop, Finset.sum_const, Finset.card_univ ] ; norm_num;
    cases k <;> simp_all +decide [ pow_succ' ] ; linarith;
  have h_card_pairs : Finset.card (Finset.filter (fun p => gf2IP k p.1 p.2 = true) (Finset.univ : Finset ((Fin k → Bool) × (Fin k → Bool)))) = Finset.sum (Finset.univ : Finset (Fin k → Bool)) (fun x => if x = 0 then 0 else 2^(k-1)) := by
    have h_card_pairs : Finset.card (Finset.filter (fun p => gf2IP k p.1 p.2 = true) (Finset.univ : Finset ((Fin k → Bool) × (Fin k → Bool)))) = Finset.sum (Finset.univ : Finset (Fin k → Bool)) (fun x => Finset.card (Finset.filter (fun y => gf2IP k x y = true) (Finset.univ : Finset (Fin k → Bool)))) := by
      simp +decide only [card_filter];
      erw [ Finset.sum_product ];
    rw [ h_card_pairs ];
    refine' Finset.sum_congr rfl fun x hx => _;
    split_ifs with h <;> simp_all +decide [ Finset.ext_iff ];
    unfold gf2IP;
    induction' ( List.finRange k ) using List.reverseRecOn with i hi <;> aesop;
  convert h_card_pairs using 1;
  norm_num [ Finset.sum_ite, Finset.filter_ne' ]

/-! ## Helper lemmas for the rectangle bound -/

/-- The XOR (pointwise) of two Bool vectors. -/
def boolXor (k : ℕ) (x y : Fin k → Bool) : Fin k → Bool :=
  fun i => xor (x i) (y i)

/-
gf2IP is "bilinear" over GF(2): XOR in the first argument corresponds
    to XOR of the results.
-/
theorem gf2IP_xor_left (k : ℕ) (x₁ x₂ y : Fin k → Bool) :
    gf2IP k (boolXor k x₁ x₂) y = xor (gf2IP k x₁ y) (gf2IP k x₂ y) := by
  unfold gf2IP;
  induction' ( List.finRange k ) using List.reverseRecOn <;> simp_all +decide [ List.foldl_append ];
  by_cases h : y ‹_› <;> by_cases h' : x₁ ‹_› <;> by_cases h'' : x₂ ‹_› <;> simp +decide [ h, h', h'', boolXor ]

/-
gf2IP of the zero vector with anything is false.
-/
theorem gf2IP_zero_left (k : ℕ) (y : Fin k → Bool) :
    gf2IP k 0 y = false := by
  unfold gf2IP;
  induction' ( List.finRange k ) using List.reverseRecOn with _ _ ih <;> aesop

/-
The "hyperplane" for a non-zero vector has exactly 2^(k-1) elements.
    Extracted from the gf2_ones_count proof.
-/
theorem gf2IP_hyperplane_card (k : ℕ) (hk : 0 < k) (a : Fin k → Bool) (ha : a ≠ 0) :
    (Finset.univ.filter (fun b => gf2IP k a b = true)).card = 2^(k-1) := by
  -- For a non-zero vector a, pick index i with a(i) = true. The involution f(y)(j) = if j = i then !y(j) else y(j) maps {gf2IP = true} bijectively to {gf2IP = false} because flipping bit i flips the inner product (since a(i) = true). Since these two sets partition the universe of size 2^k, each has size 2^(k-1).
  obtain ⟨i, hi⟩ : ∃ i : Fin k, a i = true := by
    contrapose! ha; aesop;
  let f := fun y : Fin k → Bool => fun j => if j = i then !y j else y j
  have h_bij : {b : Fin k → Bool | gf2IP k a b = true} = Finset.image f {b : Fin k → Bool | gf2IP k a b = false} := by
    -- By definition of $f$, we know that $gf2IP k a (f y) = !gf2IP k a y$.
    have h_f : ∀ y : Fin k → Bool, gf2IP k a (f y) = !gf2IP k a y := by
      intro y
      simp [f, gf2IP];
      -- By definition of $f$, we know that $gf2IP k a (f y) = !gf2IP k a y$ because flipping the $i$-th bit of $y$ flips the inner product.
      have h_f : ∀ (l : List (Fin k)), List.foldl (fun acc j => acc ^^ a j && if j = i then !y j else y j) false l = !List.foldl (fun acc j => acc ^^ a j && y j) false l ↔ (List.countP (fun j => j = i) l) % 2 = 1 := by
        intro l; induction' l using List.reverseRecOn with l ih <;> simp_all +decide [ List.countP_cons ] ;
        grind;
      simp_all +decide [ List.countP_eq_length_filter ];
      rw [ List.filter_eq ] ; aesop;
    -- By definition of $f$, we know that $f$ is injective.
    have h_inj : Function.Injective f := by
      intro x y hxy; ext j; replace hxy := congr_fun hxy j; aesop;
    ext y; simp;
    exact ⟨ fun hy => ⟨ f y, by aesop ⟩, by rintro ⟨ x, hx, rfl ⟩ ; aesop ⟩;
  -- Since $f$ is a bijection, the cardinalities of the two sets are equal.
  have h_card_eq : (Finset.filter (fun b => gf2IP k a b = true) (Finset.univ : Finset (Fin k → Bool))).card = (Finset.filter (fun b => gf2IP k a b = false) (Finset.univ : Finset (Fin k → Bool))).card := by
    rw [ Set.ext_iff ] at h_bij;
    rw [ show ( Finset.filter ( fun b => gf2IP k a b = true ) Finset.univ ) = Finset.image f ( Finset.filter ( fun b => gf2IP k a b = false ) Finset.univ ) by ext; aesop ] ; rw [ Finset.card_image_of_injective _ fun x y hxy => by ext j; by_cases hj : j = i <;> replace hxy := congr_fun hxy j <;> aesop ] ;
  -- Since these two sets partition the universe of size $2^k$, their cardinalities add up to $2^k$.
  have h_card_sum : (Finset.filter (fun b => gf2IP k a b = true) (Finset.univ : Finset (Fin k → Bool))).card + (Finset.filter (fun b => gf2IP k a b = false) (Finset.univ : Finset (Fin k → Bool))).card = 2 ^ k := by
    rw [ Finset.card_filter, Finset.card_filter ];
    rw [ ← Finset.sum_add_distrib, Finset.sum_congr rfl fun _ _ => by aesop, Finset.sum_const, Finset.card_univ ] ; norm_num [ pow_succ' ];
  cases k <;> simp_all +decide [ pow_succ' ] ; linarith

/-
B is contained in a hyperplane when there's a 1-rect.
-/
theorem gf2_B_le_hyperplane (k : ℕ) (hk : 0 < k)
    (A B : Finset (Fin k → Bool))
    (hA : A.Nonempty) (hB : B.Nonempty)
    (h1 : ∀ a ∈ A, ∀ b ∈ B, gf2IP k a b = true) :
    B.card ≤ 2 ^ (k - 1) := by
  obtain ⟨ a, ha ⟩ := hA;
  -- Since $a \neq 0$, the set $\{b \mid \text{gf2IP } k a b = \text{true}\}$ has size $2^{k-1}$ by the hyperplane cardinality theorem.
  have h_hyperplane_card : (Finset.univ.filter (fun b => gf2IP k a b = true)).card = 2^(k-1) := by
    apply gf2IP_hyperplane_card k hk a;
    rintro rfl; specialize h1 _ ha _ hB.choose_spec; simp_all +decide [ gf2IP_zero_left ] ;
  exact h_hyperplane_card ▸ Finset.card_le_card fun x hx => by aesop;

/-- The annihilator of S under gf2IP: all d with gf2IP k d b = false for all b ∈ S. -/
def gf2Ann (k : ℕ) (S : Finset (Fin k → Bool)) : Finset (Fin k → Bool) :=
  Finset.univ.filter (fun d => ∀ b ∈ S, gf2IP k d b = false)

/-
The annihilator-product formula: |ann(S)| * |ann(ann(S))| = 2^k.
    This follows from the fact that ann(S) is a GF(2)-subspace and
    the standard bilinear form is non-degenerate.
-/
set_option maxHeartbeats 800000 in
theorem gf2Ann_product (k : ℕ) (S : Finset (Fin k → Bool)) :
    (gf2Ann k S).card * (gf2Ann k (gf2Ann k S)).card = 2 ^ k := by
  convert AUY83.gf2IP_xor_left;
  revert S;
  refine' fun S => iff_of_true _ _;
  · -- Let $W = \text{ann}(S)$.
    set W := gf2Ann k S with hW;
    -- For any $b \in \{0,1\}^k$, consider the map $d \mapsto d \cdot b$.
    have h_map : ∀ b : (Fin k) → Bool, (∑ d ∈ W, (-1 : ℤ) ^ (gf2IP k d b).toNat) = if b ∈ gf2Ann k W then (W.card : ℤ) else 0 := by
      intro b
      by_cases hb : b ∈ gf2Ann k W;
      · nontriviality;
        simp_all +decide;
        convert Finset.sum_const ( 1 : ℤ );
        · grind +locals;
        · norm_num;
      · -- Since $b \notin \text{ann}(W)$, there exists some $d_0 \in W$ such that $gf2IP k d_0 b = 1$.
        obtain ⟨d₀, hd₀⟩ : ∃ d₀ ∈ W, gf2IP k d₀ b = true := by
          grind +locals;
        -- Since $d₀ \in W$, we have $d₀ \cdot b = 1$. Therefore, the sum $\sum_{d \in W} (-1)^{d \cdot b}$ can be paired as $(d, d₀ \oplus d)$.
        have h_pair : ∑ d ∈ W, (-1 : ℤ) ^ (gf2IP k d b).toNat = ∑ d ∈ W, (-1 : ℤ) ^ (gf2IP k (boolXor k d₀ d) b).toNat := by
          apply Finset.sum_bij (fun d _ => boolXor k d₀ d);
          · intro a ha; simp_all +decide [ gf2Ann ] ;
            intro b hb; have := gf2IP_xor_left k d₀ a b; aesop;
          · simp +decide [ funext_iff, boolXor ];
          · intro b hb; use boolXor k d₀ b; simp_all +decide;
            simp_all +decide [ gf2Ann ];
            simp_all +decide [ gf2IP_xor_left ];
            ext i; simp +decide [ boolXor ] ;
          · unfold boolXor; aesop;
        -- Since $d₀ \cdot b = 1$, we have $(-1)^{d₀ \cdot b} = -1$.
        have h_neg : ∀ d ∈ W, (-1 : ℤ) ^ (gf2IP k (boolXor k d₀ d) b).toNat = -(-1 : ℤ) ^ (gf2IP k d b).toNat := by
          grind +suggestions;
        rw [ Finset.sum_congr rfl h_neg ] at h_pair ; norm_num at * ; split_ifs ; linarith;
    -- Summing over all $b \in \{0,1\}^k$, we get $\sum_{b \in \{0,1\}^k} \sum_{d \in W} (-1)^{d \cdot b} = \sum_{d \in W} \sum_{b \in \{0,1\}^k} (-1)^{d \cdot b}$.
    have h_sum : ∑ b : (Fin k) → Bool, (∑ d ∈ W, (-1 : ℤ) ^ (gf2IP k d b).toNat) = ∑ d ∈ W, (∑ b : (Fin k) → Bool, (-1 : ℤ) ^ (gf2IP k d b).toNat) := by
      exact Finset.sum_comm;
    -- For any $d \in W$, $\sum_{b \in \{0,1\}^k} (-1)^{d \cdot b}$ is equal to $2^k$ if $d = 0$ and $0$ otherwise.
    have h_inner : ∀ d : (Fin k) → Bool, (∑ b : (Fin k) → Bool, (-1 : ℤ) ^ (gf2IP k d b).toNat) = if d = 0 then 2 ^ k else 0 := by
      intro d; split_ifs <;> simp_all +decide;
      · rw [ show gf2IP k 0 = fun _ => false from funext fun _ => gf2IP_zero_left _ _ ] ; norm_num [ Finset.card_univ ];
      · -- Since $d \neq 0$, there exists some $i$ such that $d_i = 1$.
        obtain ⟨i, hi⟩ : ∃ i : Fin k, d i = true := by
          exact not_forall_not.mp fun h => ‹¬d = 0› <| funext fun i => by simpa using h i;
        -- Since $d_i = 1$, we can pair each $b$ with $b'$ where $b'$ is obtained by flipping the $i$-th bit of $b$.
        have h_pair : ∑ b : (Fin k) → Bool, (-1 : ℤ) ^ (gf2IP k d b).toNat = ∑ b : (Fin k) → Bool, (-1 : ℤ) ^ (gf2IP k d (Function.update b i (¬b i))).toNat := by
          apply Finset.sum_bij (fun b _ => Function.update b i (¬b i));
          · simp;
          · intro a₁ _ a₂ _ h; ext j; by_cases hj : j = i <;> replace h := congr_fun h j <;> aesop;
          · exact fun b _ => ⟨ Function.update b i ( ¬b i ), Finset.mem_univ _, by simp +decide ⟩;
          · simp +decide;
        -- Since $d_i = 1$, we have $gf2IP k d (Function.update b i (¬b i)) = gf2IP k d b + 1$.
        have h_flip : ∀ b : (Fin k) → Bool, gf2IP k d (Function.update b i (¬b i)) = !gf2IP k d b := by
          intro b; unfold gf2IP; simp +decide [ Function.update_apply ] ;
          have h_flip : ∀ (l : List (Fin k)), List.foldl (fun acc i_1 => acc ^^ d i_1 && if i_1 = i then !b i else b i_1) false l = !List.foldl (fun acc i => acc ^^ d i && b i) false l ↔ (List.count i l) % 2 = 1 := by
            intro l; induction' l using List.reverseRecOn with l ih <;> simp_all +decide;
            grind;
          simp_all +decide;
        norm_num [ h_flip ] at h_pair ⊢;
        norm_num [ show ∀ b : Fin k → Bool, ( -1 : ℤ ) ^ ( gf2IP k d ( Function.update b i !b i ) |> Bool.toNat ) = - ( -1 : ℤ ) ^ ( gf2IP k d b |> Bool.toNat ) by intros b; specialize h_flip b; cases h : gf2IP k d b <;> simp_all +decide [ pow_succ' ] ] at h_pair ⊢ ; linarith;
    simp_all +decide;
    rw [ if_pos ] at h_sum;
    · norm_cast at h_sum ; linarith;
    · exact Finset.mem_filter.mpr ⟨ Finset.mem_univ _, fun _ _ => by simp +decide [ gf2IP_zero_left ] ⟩;
  · apply_rules [ gf2IP_xor_left ]

/-
For a₀ ∉ ann(S), the set {b ∈ ann(ann(S)) | gf2IP k a₀ b = true}
    has exactly half the elements of ann(ann(S)).
-/
theorem gf2Ann_half_true (k : ℕ) (hk : 0 < k) (S : Finset (Fin k → Bool))
    (a₀ : Fin k → Bool) (ha₀ : a₀ ∉ gf2Ann k S) :
    2 * ((gf2Ann k (gf2Ann k S)).filter (fun b => gf2IP k a₀ b = true)).card =
    (gf2Ann k (gf2Ann k S)).card := by
  have _hk := hk
  -- Since $a₀ ∉ gf2Ann k S$, there exists $s₀ ∈ S$ such that $gf2IP k a₀ s₀ = true$.
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ ∈ S, gf2IP k a₀ s₀ = true := by
    contrapose! ha₀; unfold gf2Ann at *; aesop;
  -- The map b ↦ boolXor k s₀ b is a bijection on gf2Ann k (gf2Ann k S) that flips the value of gf2IP k a₀ b.
  have h_bij : Finset.filter (fun b => gf2IP k a₀ b = true) (gf2Ann k (gf2Ann k S)) = Finset.image (fun b => boolXor k s₀ b) (Finset.filter (fun b => gf2IP k a₀ b = false) (gf2Ann k (gf2Ann k S))) := by
    ext b;
    constructor;
    · intro hb
      have hb_ann : boolXor k s₀ b ∈ gf2Ann k (gf2Ann k S) := by
        simp_all +decide [ gf2Ann ];
        intro d hd; have := hb.1 d hd; simp_all +decide [ gf2IP_xor_left ] ;
        rw [ show gf2IP k s₀ d = gf2IP k d s₀ from ?_ ] ; aesop;
        unfold gf2IP; simp +decide [ List.finRange ] ;
        grind;
      have hb_flip : gf2IP k a₀ (boolXor k s₀ b) = !gf2IP k a₀ b := by
        have hb_flip : gf2IP k a₀ (boolXor k s₀ b) = xor (gf2IP k a₀ s₀) (gf2IP k a₀ b) := by
          convert gf2IP_xor_left k s₀ b a₀ using 1;
          · -- By definition of gf2IP, we have gf2IP k x y = gf2IP k y x.
            have h_symm : ∀ x y : Fin k → Bool, gf2IP k x y = gf2IP k y x := by
              intros x y
              simp [gf2IP];
              grind;
            exact h_symm _ _;
          · -- By definition of gf2IP, we know that gf2IP k x y = gf2IP k y x.
            have h_symm : ∀ x y : Fin k → Bool, gf2IP k x y = gf2IP k y x := by
              intros x y
              simp [gf2IP];
              grind;
            rw [ h_symm a₀ s₀, h_symm a₀ b ];
        aesop;
      simp +zetaDelta at *;
      exact ⟨ boolXor k s₀ b, ⟨ hb_ann, by aesop ⟩, by ext i; unfold boolXor; aesop ⟩;
    · simp +zetaDelta at *;
      rintro x hx₁ hx₂ rfl; simp_all +decide [ gf2Ann ] ;
      constructor;
      · intro b hb; specialize hx₁ b hb; simp_all +decide [ gf2IP_xor_left ] ;
        rw [ ← hb s₀ hs₀.1 ];
        unfold gf2IP; simp +decide [ Bool.and_comm ] ;
      · have h_xor : gf2IP k a₀ (boolXor k s₀ x) = xor (gf2IP k a₀ s₀) (gf2IP k a₀ x) := by
          convert gf2IP_xor_left k s₀ x a₀ using 1;
          · unfold gf2IP; simp +decide [ boolXor ] ;
            grind;
          · -- By definition of gf2IP, we know that gf2IP k a₀ s₀ = gf2IP k s₀ a₀ and gf2IP k a₀ x = gf2IP k x a₀.
            have h_symm : ∀ (x y : Fin k → Bool), gf2IP k x y = gf2IP k y x := by
              unfold gf2IP;
              grind;
            rw [ h_symm a₀ s₀, h_symm a₀ x ];
        aesop;
  -- Since the map is a bijection, the cardinalities of the two sets are equal.
  have h_card_eq : (Finset.filter (fun b => gf2IP k a₀ b = true) (gf2Ann k (gf2Ann k S))).card = (Finset.filter (fun b => gf2IP k a₀ b = false) (gf2Ann k (gf2Ann k S))).card := by
    rw [ h_bij, Finset.card_image_of_injective ];
    intro b₁ b₂ h; ext i; replace h := congr_fun h i; unfold boolXor at h; aesop;
  have h_card_eq : (Finset.filter (fun b => gf2IP k a₀ b = true) (gf2Ann k (gf2Ann k S))).card + (Finset.filter (fun b => gf2IP k a₀ b = false) (gf2Ann k (gf2Ann k S))).card = (gf2Ann k (gf2Ann k S)).card := by
    rw [ Finset.card_filter, Finset.card_filter ];
    simpa only [ ← Finset.sum_add_distrib ] using Finset.card_eq_sum_ones _ ▸ by congr; ext; aesop;
  grind

/-
For any 1-rectangle A × B of the GF(2) inner product, |A| * |B| ≤ 2^(k-1).
-/
theorem gf2_rect_bound (k : ℕ) (hk : 0 < k)
    (A B : Finset (Fin k → Bool))
    (hA : A.Nonempty) (hB : B.Nonempty)
    (h1 : ∀ a ∈ A, ∀ b ∈ B, gf2IP k a b = true) :
    A.card * B.card ≤ 2 ^ (k - 1) := by
  -- By gf2Ann_product and gf2Ann_half_true:
  have h_bound : A.card * B.card ≤ (gf2Ann k B).card * ((gf2Ann k (gf2Ann k B)).card / 2) := by
    apply mul_le_mul;
    · obtain ⟨ a₀, ha₀ ⟩ := hA;
      -- Let $D = \{d \mid d = a \oplus a₀, a \in A\}$.
      set D := A.image (fun a => boolXor k a a₀);
      -- Since $D \subseteq \text{ann}(B)$, we have $|D| \leq |\text{ann}(B)|$.
      have hD_subset_ann : D ⊆ gf2Ann k B := by
        intro d hd;
        unfold gf2Ann;
        obtain ⟨ a, ha, rfl ⟩ := Finset.mem_image.mp hd; simp_all +decide [ gf2IP_xor_left ] ;
      refine' le_trans _ ( Finset.card_mono hD_subset_ann );
      rw [ Finset.card_image_of_injective _ fun x y hxy => by ext i; have := congr_fun hxy i; unfold boolXor at this; aesop ];
    · have hB_subset : B ⊆ ((gf2Ann k (gf2Ann k B)).filter (fun b => gf2IP k (Classical.choose hA) b = true)) := by
        intro b hb; have := Classical.choose_spec hA; simp_all +decide [ gf2Ann ] ;
        intro d hd; specialize hd b hb; simp_all +decide [ gf2IP ] ;
        grind;
      have hB_card : 2 * ((gf2Ann k (gf2Ann k B)).filter (fun b => gf2IP k (Classical.choose hA) b = true)).card = (gf2Ann k (gf2Ann k B)).card := by
        apply_rules [ gf2Ann_half_true ];
        exact fun h => by have := h1 _ ( Classical.choose_spec hA ) _ ( Classical.choose_spec hB ) ; exact absurd ( Finset.mem_filter.mp h |>.2 _ ( Classical.choose_spec hB ) ) ( by aesop ) ;
      exact Nat.le_div_iff_mul_le zero_lt_two |>.2 ( by linarith [ Finset.card_le_card hB_subset ] );
    · exact Nat.zero_le _;
    · grind +revert;
  have := gf2Ann_product k B; rcases k with ( _ | k ) <;> simp_all +decide [ pow_succ' ] ;
  nlinarith [ Nat.div_mul_le_self ( Finset.card ( gf2Ann ( k + 1 ) ( gf2Ann ( k + 1 ) B ) ) ) 2 ]

end AUY83
