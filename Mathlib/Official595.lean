/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
/- Modified for independent verification, working proof 33.
   The cover definition and main theorem signature come from
   https://github.com/google-deepmind/formal-conjectures/blob/4e127f6ac19a4dab364af1e8d6cb43a23d47067a/FormalConjectures/ErdosProblems/595.lean
   Only the needed Mathlib modules and our completed proof are imported.
   The project attributes, variants and unproved body are excluded. -/
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Fintype.EquivFin
import Erdos595

set_option autoImplicit false

open SimpleGraph Set

namespace Erdos595

def IsCountableUnionOfTriangleFree {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ H : ℕ → SimpleGraph V, (∀ i, (H i).CliqueFree 3) ∧ G = ⨆ i, H i

universe u

private theorem fromRelation :
    ∃ (V : Type u) (_ : Infinite V) (G : SimpleGraph V),
      G.CliqueFree 4 ∧ ¬IsCountableUnionOfTriangleFree G := by
  classical
  obtain ⟨V, E, unc, sym, irr, k4, noCover⟩ := _root_.erdos_595
  let G : SimpleGraph (ULift.{u} V) :=
    { Adj := fun x y => E x.down y.down
      symm := ⟨fun x y => sym x.down y.down⟩
      loopless := ⟨fun x => irr x.down⟩ }
  refine ⟨ULift.{u} V, ?_, G, ?_, ?_⟩
  · refine ⟨fun h => ?_⟩
    let _ : Finite (ULift.{u} V) := h
    let _ := Fintype.ofFinite (ULift.{u} V)
    let e := Fintype.equivFin (ULift.{u} V)
    exact unc ⟨fun x => (e ⟨x⟩).val,
      fun _ _ he => congrArg ULift.down (e.injective (Fin.ext he))⟩
  · intro s hs
    let e := (Finset.equivFinOfCardEq hs.card_eq).symm
    apply k4 (fun i => (e i).val.down)
    intro i j hij
    have hp : (↑s : Set (ULift.{u} V)).Pairwise G.Adj := hs.isClique
    exact hp (e i).property (e j).property
      (fun he => hij (e.injective (Subtype.ext he)))
  · rintro ⟨H, free, cov⟩
    refine noCover ⟨fun n x y => (H n).Adj ⟨x⟩ ⟨y⟩, ?_, ?_⟩
    · intro n x y z xy yz xz
      exact free n {ULift.up x, ULift.up y, ULift.up z}
        (is3Clique_triple_iff.mpr ⟨xy, xz, yz⟩)
    · intro x y h
      have adj : G.Adj ⟨x⟩ ⟨y⟩ := h
      rw [cov] at adj
      exact iSup_adj.mp adj

theorem erdos_595 :
    ∃ (V : Type*) (_ : Infinite V) (G : SimpleGraph V),
      G.CliqueFree 4 ∧ ¬IsCountableUnionOfTriangleFree G := by
  exact fromRelation

end Erdos595

set_option pp.universes true in
#check Erdos595.erdos_595
#print axioms Erdos595.erdos_595
