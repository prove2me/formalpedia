-- Prove2me | Theorems.hex_ff.hex_fb.Thm_UpperTheory_V_Br_eigEx
-- name    : UpperTheory.V.Br.eigEx
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T16:53:16.653142+00:00
-- url     : https://prove2.me/theorems/fffb57ce-0cae-51df-bf52-750e58601142
-- title:
--   Br: eig Ex
-- statement:
--   The Br construction uses the eig Ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/CrystallineBaseChange/ExistsEigenform.lean#L212-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/CrystallineBaseChange/ExistsEigenform.lean#L212-L214

import Definitions.hex_bf.hex_57.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SimultaneousEigenvectors_SimEig
import Definitions.hex_90.hex_43.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_CrystallineBaseChange_RnStmt
import Definitions.hex_ba.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_HeckeEx
import Definitions.hex_f0.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_FinDim
import Definitions.hex_af.hex_2d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_CrystallineBaseChange_ExistsEigenform
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CongruenceSubgroup UpperHalfPlane UpperTheory.V.Af UpperTheory.V.Sd
open scoped MatrixGroups ModularForm
noncomputable section

theorem UpperTheory.V.Br.eigEx :
    UpperTheory.V.Br.EigEx := by sorry
