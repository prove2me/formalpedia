-- Prove2me | Theorems.hex_e5.hex_f5.Thm_Formalism_L2_Col_reducedMatrix_mul
-- name    : Formalism.L2.Col.reducedMatrix_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:19:19.536186+00:00
-- url     : https://prove2.me/theorems/e5f5cfee-0706-5203-be7b-3ee214464f2c
-- title:
--   Col: reduced Matrix mul
-- statement:
--   The Col construction uses the reduced Matrix mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/StdBasisFlagSubmoduleOfBlockTriangular.lean#L89-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/StdBasisFlagSubmoduleOfBlockTriangular.lean#L89-L97

import Definitions.hex_89.hex_bf.Def_Formalism_LocalToGlobal_Columns_ChainOneB
import Definitions.hex_af.hex_b8.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_ChainCounts
import Definitions.hex_3b.hex_d1.Def_Formalism_LocalToGlobal_Columns_StdBasisFlagSubmoduleOfBlockTriangular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}

theorem Formalism.L2.Col.reducedMatrix_mul (hq0 : (q : E) ≠ 0) {n c : ℕ} {κ κ' : Sp E (n + c) ≃ₗ[E] Sp E (n + c)}
    (hκ : κ ∈ stabL E (n + c) (LocE.lamY P q n c fun i => i + 1)) (hκ' : κ' ∈ stabL E (n + c) (LocE.lamY P q n c fun i => i + 1)) :
    ob2M P q (κ * κ') = ob2M P q κ * ob2M P q κ' := by sorry
