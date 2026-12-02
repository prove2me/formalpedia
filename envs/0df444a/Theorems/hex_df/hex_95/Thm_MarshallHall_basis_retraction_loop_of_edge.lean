-- Prove2me | Theorems.hex_df.hex_95.Thm_MarshallHall_basis_retraction_loop_of_edge
-- name    : MarshallHall.basis_retraction_loop_of_edge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:09:05.212441+00:00
-- url     : https://prove2.me/theorems/df95054f-c26e-5c6f-947e-ba0a83edc268
-- title:
--   Marshall Hall: basis retraction loop of edge
-- statement:
--   The Marshall Hall construction uses the basis retraction loop of edge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/CoreSupport.lean#L127-L164
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/CoreSupport.lean#L127-L164

import Definitions.hex_f1.hex_66.Def_MarshallHall_GraphBasis
import Definitions.hex_e5.hex_22.Def_MarshallHall_FreeFactor
import Definitions.hex_65.hex_00.Def_MarshallHall_CoreSupport
set_option autoImplicit true
open Set Function
open CategoryTheory CategoryTheory.SingleObj Quiver FreeGroup
noncomputable section
open MarshallHall
universe u
variable {G : Type u} [Groupoid.{u} G] [IsFreeGroupoid G]
attribute [local instance] _p2m_inst_isIso_of_symm
set_option backward.isDefEq.respectTransparency false

theorem MarshallHall.basis_retraction_loop_of_edge
    {T : WideSubquiver (Symmetrify (IsFreeGroupoid.Generators G))}
    [Arborescence T]
    (P : Set (Quiver.Total (IsFreeGroupoid.Generators G)))
    {a b : IsFreeGroupoid.Generators G} (e : a ⟶ b)
    (heP : ⟨a, b, e⟩ ∈ P) :
    retractBasisElement (spanningTreeBasis T) (basisSupport (T := T) P)
      (IsFreeGroupoid.SpanningTree.loopOfHom T (IsFreeGroupoid.of e)) =
      IsFreeGroupoid.SpanningTree.loopOfHom T (IsFreeGroupoid.of e) := by sorry
