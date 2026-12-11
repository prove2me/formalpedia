-- Prove2me | Theorems.hex_de.hex_a3.Thm_P2M_GlobalTheory_SiegCover_unitOn_one__cabbe0a8c7e4
-- name    : P2M_GlobalTheory_SiegCover_unitOn_one__cabbe0a8c7e4
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T21:15:18.576325+00:00
-- url     : https://prove2.me/theorems/dea3adaf-13b8-5317-b69b-86da1e45604f
-- title:
--   P2 M Global Theory Sieg Cover unit On one  cabbe0a8c7e4: P2 M Global Theory Sieg Cover unit On one  cabbe0a8c7e4
-- statement:
--   The P2 M Global Theory Sieg Cover unit On one  cabbe0a8c7e4 construction uses the P2 M Global Theory Sieg Cover unit On one  cabbe0a8c7e4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OmegaStdAddNsmul.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OmegaStdAddNsmul.lean#L19-L20

import Mathlib
import Definitions.hex_3f.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SRelOneOneIff
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_5b.hex_d7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__SiegelToroidalIntegral_e42d91fa8fb07a06
import Definitions.hex_c1.hex_95.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelObjectPullbackExistsAndPrincipal
import Definitions.hex_12.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilIsGrpPullbackOfCommute
import Definitions.hex_bf.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaStdAddNsmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZM GlobalTheory.SiegLev GlobalTheory.SiegelTor
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.SiegCover

theorem P2M_GlobalTheory_SiegCover_unitOn_one__cabbe0a8c7e4 {R : Type} [CommRing R] : unitOn (1 : Rˣ) = 1 := by sorry

alias «GlobalTheory».«SiegCover».«unitOn_one'» := P2M_GlobalTheory_SiegCover_unitOn_one__cabbe0a8c7e4
