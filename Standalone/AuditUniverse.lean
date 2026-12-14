import Erdos595
set_option autoImplicit false

namespace IndependentAuditUniverse

universe u

structure SimpleGraph (V : Type u) where
  adj : V → V → Prop
  symmetric : ∀ x y, adj x y → adj y x
  loopfree : ∀ x, ¬ adj x x

variable {V : Type u}

def HasClique (G : SimpleGraph V) (n : Nat) :=
  ∃ e : Fin n → V, Function.Injective e ∧ ∀ i j, i ≠ j → G.adj (e i) (e j)

def Infinite (V : Type u) := ¬ ∃ (n : Nat) (f : V → Fin n), Function.Injective f

def CountableUnionOfTriangleFree (G : SimpleGraph V) :=
  ∃ H : Nat → SimpleGraph V, (∀ n, ¬ HasClique (H n) 3) ∧
    ∀ x y, G.adj x y ↔ ∃ n, (H n).adj x y

theorem triple {G : SimpleGraph V} {x y z : V}
    (a : G.adj x y) (b : G.adj y z) (c : G.adj x z) : HasClique G 3 := by
  let e (i : Fin 3) := match i.val with
    | 0 => x
    | 1 => y
    | _ => z
  have edges : ∀ i j : Fin 3, i ≠ j → G.adj (e i) (e j) := by
    have split (t : Fin 3) : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    intro i j h
    rcases split i with rfl|rfl|rfl <;> rcases split j with rfl|rfl|rfl
    · exact (h rfl).elim
    · exact a
    · exact c
    · exact G.symmetric _ _ a
    · exact (h rfl).elim
    · exact b
    · exact G.symmetric _ _ c
    · exact G.symmetric _ _ b
    · exact (h rfl).elim
  refine ⟨e,?_,edges⟩
  intro i j eq
  exact Classical.byContradiction fun neq => G.loopfree _ (eq ▸ edges i j neq : G.adj (e j) (e j))

/-- Lift the witness to an arbitrary universe. A graph is represented by its
symmetric, loop-free adjacency relation. Cliques are injective copies of
complete graphs, and a union is pointwise equality of the edge relations. -/
theorem audit : ∃ (V : Type u) (G : SimpleGraph V),
    Infinite V ∧ ¬ HasClique G 4 ∧ ¬ CountableUnionOfTriangleFree G := by
  obtain ⟨V,E,unc,sym,irr,k4,no⟩ := _root_.erdos_595
  let G : SimpleGraph (ULift.{u} V) :=
    ⟨fun x y => E x.down y.down,fun _ _ h => sym _ _ h,fun _ => irr _⟩
  refine ⟨ULift.{u} V,G,?_,?_,?_⟩
  · rintro ⟨n,f,h⟩
    exact unc ⟨fun x => (f (ULift.up x)).val,
      fun _ _ he => congrArg ULift.down (h (Fin.ext he))⟩
  · rintro ⟨e,_,h⟩
    exact k4 (fun i => (e i).down) h
  · rintro ⟨H,free,cov⟩
    exact no ⟨fun n x y => (H n).adj ⟨x⟩ ⟨y⟩,
      fun n _ _ _ a b c => free n (triple a b c),
      fun x y h => (cov ⟨x⟩ ⟨y⟩).mp h⟩

#print axioms audit
set_option pp.universes true in
#check audit
end IndependentAuditUniverse
