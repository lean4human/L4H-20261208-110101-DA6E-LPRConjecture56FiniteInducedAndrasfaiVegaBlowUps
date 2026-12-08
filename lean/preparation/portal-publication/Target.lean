import Mathlib.Combinatorics.SimpleGraph.Clique

universe u

/-- Definition 1.1. The finite set being counted consists of sequence positions. -/
def LPR56.HasD {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop := by
  classical
  exact ∀ m : ℕ, 1 ≤ m → m ≤ k → ∀ x : Fin (3 * m) → V,
    ∃ y : V, m + 1 ≤ (Finset.univ.filter fun j => G.Adj (x j) y).card

/-- A surjective map preserving and reflecting adjacency specifies a blow-up
with a nonempty independent class over each vertex of the base. -/
def LPR56.IsBlowUp {V B : Type*} (G : SimpleGraph V) (H : SimpleGraph B) : Prop :=
  ∃ q : V → B, Function.Surjective q ∧ ∀ v w, G.Adj v w ↔ H.Adj (q v) (q w)

/-- On labels from 0 to 3i−2 the cyclic difference criterion of §1.1 is
equivalent to the absolute difference lying between i and 2i−1. -/
def LPR56.andrasfaiEdge (i a b : ℕ) : Prop :=
  (i ≤ a - b ∧ a - b < 2 * i) ∨ (i ≤ b - a ∧ b - a < 2 * i)

/-- The Andrásfai graph Γᵢ for i ≥ 1. -/
def LPR56.andrasfai (i : ℕ) : SimpleGraph (Fin (3 * i - 1)) where
  Adj a b := andrasfaiEdge i a.val b.val
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨by
    intro a
    simp only [andrasfaiEdge, Nat.sub_self]
    omega⟩

/-- The outer labels 0,…,7 are a,v,c,u,b,w,x,y in that order. -/
def LPR56.outerForward (a b : ℕ) : Prop :=
  (a < 6 ∧ b < 6 ∧ b = (a + 1) % 6) ∨
  (a = 6 ∧ (b = 0 ∨ b = 2 ∨ b = 4 ∨ b = 7)) ∨
  (a = 7 ∧ (b = 1 ∨ b = 3 ∨ b = 5))

/-- The red, green and blue inner classes attach to {a,u}, {b,v} and {c,w}. -/
def LPR56.attachment (i inner outer : ℕ) : Prop :=
  (inner < i ∧ (outer = 0 ∨ outer = 3)) ∨
  (i ≤ inner ∧ inner < 2 * i ∧ (outer = 4 ∨ outer = 1)) ∨
  (2 * i ≤ inner ∧ (outer = 2 ∨ outer = 5))

/-- The full Vega graph Υᵢ⁰⁰ from §4 for i ≥ 2. -/
def LPR56.vegaFull (i : ℕ) : SimpleGraph (Fin (3 * i - 1) ⊕ Fin 8) where
  Adj a b :=
    match a, b with
    | .inl a, .inl b => (andrasfai i).Adj a b
    | .inl t, .inr a | .inr a, .inl t => attachment i t.val a.val
    | .inr a, .inr b => outerForward a.val b.val ∨ outerForward b.val a.val
  symm := ⟨by
    intro a b h
    cases a <;> cases b
    · exact (andrasfai i).adj_symm h
    · exact h
    · exact h
    · exact Or.symm h⟩
  loopless := ⟨by
    rintro (a | a)
    · exact (andrasfai i).irrefl
    · change ¬ (outerForward a.val a.val ∨ outerForward a.val a.val)
      unfold outerForward
      omega⟩

/-- Vertices of Υᵢ^{μν}. A true flag denotes deletion of the indicated vertex. -/
def LPR56.vegaVertices (i : ℕ) (deleteY deleteGreen : Bool) :
    Set (Fin (3 * i - 1) ⊕ Fin 8) :=
  { v | match v with
    | .inl t => deleteGreen = false ∨ t.val ≠ 2 * i - 1
    | .inr a => deleteY = false ∨ a.val ≠ 7 }

def LPR56.vega (i : ℕ) (deleteY deleteGreen : Bool) :
    SimpleGraph (vegaVertices i deleteY deleteGreen) :=
  (vegaFull i).induce (vegaVertices i deleteY deleteGreen)

/-- Łuczak–Polcyn–Reiher, arXiv:2406.10745v1, §5.2, Conjecture 5.6. -/
def wishpool_target_prop : Prop :=
  ∀ (V : Type u) (_ : Nonempty V) (G : SimpleGraph V),
    Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G →
    LPR56.HasD G 4 →
    ∀ W : Finset V, ∃ U : Finset V, W ⊆ U ∧
      ((∃ i : ℕ, 1 ≤ i ∧ LPR56.IsBlowUp (G.induce (U : Set V)) (LPR56.andrasfai i)) ∨
       (∃ (i : ℕ) (deleteY deleteGreen : Bool), 2 ≤ i ∧
         LPR56.IsBlowUp (G.induce (U : Set V)) (LPR56.vega i deleteY deleteGreen)))
