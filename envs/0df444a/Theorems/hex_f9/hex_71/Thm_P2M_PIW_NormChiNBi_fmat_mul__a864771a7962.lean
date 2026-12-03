-- Prove2me | Theorems.hex_f9.hex_71.Thm_P2M_PIW_NormChiNBi_fmat_mul__a864771a7962
-- name    : P2M_PIW_NormChiNBi_fmat_mul__a864771a7962
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T09:04:50.806122+00:00
-- url     : https://prove2.me/theorems/f971afc2-268c-5cad-bc0f-f60d38a1e6bd
-- title:
--   P2 M PIW Norm Chi NBi fmat mul  a864771a7962: P2 M PIW Norm Chi NBi fmat mul  a864771a7962
-- statement:
--   The P2 M PIW Norm Chi NBi fmat mul  a864771a7962 construction uses the P2 M PIW Norm Chi NBi fmat mul  a864771a7962 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CharacterNormMatrixInverse/FmatMulInv.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CharacterNormMatrixInverse/FmatMulInv.lean#L14-L15

import Definitions.hex_d6.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ChiNCut
import Definitions.hex_de.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CharacterNormMatrixInverse_FmatMulInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open scoped TensorProduct
open PIW PIW.NormChiNBi
variable (I : AutInst)

theorem P2M_PIW_NormChiNBi_fmat_mul__a864771a7962 (a b : I.Gf) : I.fmat (a * b) = I.fmat a * I.fmat b := by sorry

alias «PIW».«NormChiNBi».«fmat_mul'» := P2M_PIW_NormChiNBi_fmat_mul__a864771a7962
