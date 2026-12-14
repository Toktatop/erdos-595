import Official595

/- An independent re-reading of the target in a module that has no
   unproved problem declarations in its imports. -/
set_option autoImplicit false
open SimpleGraph

universe u

theorem checked_595 :
    ∃ (V : Type u) (_ : Infinite V) (G : SimpleGraph V),
      G.CliqueFree 4 ∧
        ¬ ∃ H : ℕ → SimpleGraph V, (∀ i, (H i).CliqueFree 3) ∧ G = ⨆ i, H i :=
  Erdos595.erdos_595

#print Erdos595.IsCountableUnionOfTriangleFree
#print axioms Erdos595.erdos_595
#print axioms checked_595
