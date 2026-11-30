-- Prove2me | Theorems.hex_f6.hex_5c.Thm_ReciprocityTheory_PGsh_L2_SecondCohomologyLattice_isLat_of_fg
-- name    : ReciprocityTheory.PGsh.L2.SecondCohomologyLattice.isLat_of_fg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T14:28:34.106666+00:00
-- url     : https://prove2.me/theorems/f65cad07-4577-5070-8de5-39304bdd4192
-- title:
--   Second Cohomology Lattice: is Lat of fg
-- statement:
--   The Second Cohomology Lattice construction uses the is Lat of fg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/DualLattices/ExistsSmulMemOfMemSpan.lean#L33-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/DualLattices/ExistsSmulMemOfMemSpan.lean#L33-L65

import Definitions.hex_63.hex_be.Def_ReciprocityTheory_DualLattices_TensorSpan
import Definitions.hex_ef.hex_5a.Def_Lemmata_MiscLemmasL_Imports
import Definitions.hex_6d.hex_71.Def_ReciprocityTheory_DualLattices_ExistsSmulMemOfMemSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.PGsh ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.L2.SecondCohomologyLattice
open Module
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C]

theorem ReciprocityTheory.PGsh.L2.SecondCohomologyLattice.isLat_of_fg [IsDomain R] [ValuationRing R] [IsFractionRing R C]
    {X : Type} [Fintype X] [DecidableEq X] (M : Submodule R (X → C)) (hfg : M.FG)
    (hsp : Submodule.span C (M : Set (X → C)) = ⊤) : IsLat R M := by sorry
