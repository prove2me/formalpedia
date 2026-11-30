-- Prove2me | Theorems.hex_e6.hex_04.Thm_LateralTheory_E_NeighbourhoodSystemGluing_cocone_u_eq
-- name    : LateralTheory.E.NeighbourhoodSystemGluing.cocone_u_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T21:54:52.888532+00:00
-- url     : https://prove2.me/theorems/e604e8bd-2edb-5ee1-86de-361ea2c48e4d
-- title:
--   Neighbourhood System Gluing: cocone u eq
-- statement:
--   The Neighbourhood System Gluing construction uses the cocone u eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafNSysGlueOf.lean#L9-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafNSysGlueOf.lean#L9-L14

import Definitions.hex_31.hex_f6.Def_Development_EtaleCohomology_EtaleSheaves_LeafSHSysPf
import Definitions.hex_68.hex_52.Def_Development_EtaleCohomology_EtaleSheaves_LeafNSysGlueOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.NeighbourhoodSystemGluing
open LateralTheory.E.LeafSHSysPf

theorem LateralTheory.E.NeighbourhoodSystemGluing.cocone_u_eq {R : CommRingCat.{0}} {J : Type} [SmallCategory J] [IsFiltered J]
    (D : J ⥤ CommRingCat.{0}) (u : ∀ j, R ⟶ D.obj j) (hu : ∀ {j j' : J} (g : j ⟶ j'), u j ≫ D.map g = u j')
    (c : Cocone D) (j j' : J) : u j ≫ c.ι.app j = u j' ≫ c.ι.app j' := by sorry
