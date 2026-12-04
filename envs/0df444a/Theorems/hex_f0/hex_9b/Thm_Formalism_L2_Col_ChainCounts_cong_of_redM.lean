-- Prove2me | Theorems.hex_f0.hex_9b.Thm_Formalism_L2_Col_ChainCounts_cong_of_redM
-- name    : Formalism.L2.Col.ChainCounts.cong_of_redM
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T10:18:14.145161+00:00
-- url     : https://prove2.me/theorems/f09b4024-8ab6-51c6-b351-537c45b754ca
-- title:
--   Chain Counts: cong of red M
-- statement:
--   The Chain Counts construction uses the cong of red M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/ChainCounts.lean#L195-L234
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/ChainCounts.lean#L195-L234

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_af.hex_b8.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_ChainCounts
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
open Formalism.L2.Col.ChainCounts
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem Formalism.L2.Col.ChainCounts.cong_of_redM {P : HeightOneSpectrum (𝓞 E)} (hU : UnifAt P) {N : ℕ} {e : ℕ → ℤ} {κ κ' : Sp E N ≃ₗ[E] Sp E N}
    (hκ : κ ∈ stabL E N (LocE.sclLat P (qOf P) N e)) (hκ' : κ' ∈ stabL E N (LocE.sclLat P (qOf P) N e))
    (hred : redM P e κ = redM P e κ') :
    ∀ x ∈ LocE.sclLat P (qOf P) N e, ((qOf P : E))⁻¹ • ((κ⁻¹ * κ') x - x) ∈ LocE.sclLat P (qOf P) N e := by sorry
