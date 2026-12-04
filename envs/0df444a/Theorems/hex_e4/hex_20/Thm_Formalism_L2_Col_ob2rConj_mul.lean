-- Prove2me | Theorems.hex_e4.hex_20.Thm_Formalism_L2_Col_ob2rConj_mul
-- name    : Formalism.L2.Col.ob2rConj_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:33:11.78205+00:00
-- url     : https://prove2.me/theorems/e4209f91-97ac-5940-a158-22b3551649e3
-- title:
--   Col: ob2r Conj mul
-- statement:
--   The Col construction uses the ob2r Conj mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BlockTriangularMulVecMemPartialFlag.lean#L109-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BlockTriangularMulVecMemPartialFlag.lean#L109-L119

import Definitions.hex_3b.hex_d1.Def_Formalism_LocalToGlobal_Columns_StdBasisFlagSubmoduleOfBlockTriangular
import Definitions.hex_a4.hex_cc.Def_Formalism_LocalToGlobal_Columns_BlockTriangularMulVecMemPartialFlag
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

theorem Formalism.L2.Col.ob2rConj_mul {n c : ℕ} (hq0 : (q : E) ≠ 0) (L L' : Matrix (Fin (n + c)) (Fin (n + c)) E) :
    ob2rConj q n c L * ob2rConj q n c L' = ob2rConj q n c (L * L') := by sorry
