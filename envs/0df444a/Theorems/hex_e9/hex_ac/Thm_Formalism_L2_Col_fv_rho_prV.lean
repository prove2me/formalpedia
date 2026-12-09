-- Prove2me | Theorems.hex_e9.hex_ac.Thm_Formalism_L2_Col_fv_rho_prV
-- name    : Formalism.L2.Col.fv_rho_prV
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T17:17:14.178903+00:00
-- url     : https://prove2.me/theorems/e9ac6aa9-ae67-5472-b940-04804022afac
-- title:
--   Col: fv rho pr V
-- statement:
--   The Col construction uses the fv rho pr V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedFv.lean#L20-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedFv.lean#L20-L26

import Definitions.hex_3b.hex_b5.Def_Formalism_LocalToGlobal_Columns_TiedLv
import Definitions.hex_58.hex_a8.Def_Formalism_LocalToGlobal_Columns_RecLevelLocF
import Definitions.hex_97.hex_af.Def_Formalism_LocalToGlobal_Columns_TiedFv
import Theorems.hex_fc.hex_e2.Thm_Formalism_UG_P_afsplit_prV_int

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.UG.P
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] {ST : Finset (Pl E)} {π : 𝓞 E} (v : HeightOneSpectrum (𝓞 F))

theorem Formalism.L2.Col.fv_rho_prV {P : Pl E} (hov : IsOver v P) (β : Formalism.L2.Herm.intAf F E) :
    rll_rho v P ⟨prV (E := E) v (β : E ⊗[F] Formalism.L2.Herm.Af F), afsplit_prV_int v _ β.2⟩ = resS F P β := by sorry
