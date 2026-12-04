-- Prove2me | Theorems.hex_fe.hex_bf.Thm_Formalism_L2_Col_clPf_pat_congr
-- name    : Formalism.L2.Col.clPf_pat_congr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:27:33.764857+00:00
-- url     : https://prove2.me/theorems/febf1ab5-6cdc-5aa0-a973-37e328a13c4a
-- title:
--   Col: cl Pf pat congr
-- statement:
--   The Col construction uses the cl Pf pat congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainLawPhiPf.lean#L129-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainLawPhiPf.lean#L129-L133

import Definitions.hex_59.hex_c5.Def_Formalism_LocalToGlobal_Columns_ChainLawPhiA
import Definitions.hex_5d.hex_8d.Def_Formalism_LocalToGlobal_Columns_OcbTIntOfStab
import Definitions.hex_b1.hex_ff.Def_Formalism_LocalToGlobal_Columns_FirstUnfoldingEqZeroOfNotIntegral
import Definitions.hex_e2.hex_ce.Def_Formalism_LocalToGlobal_Columns_ChainLawPhiPf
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
variable {k : Type} [CommRing k] {k₀ rS r t : ℕ}

theorem Formalism.L2.Col.clPf_pat_congr {X Y : ℕ → ℕ → k} {N A : ℕ} (hrA : r ≤ A) (hAN : A ≤ N) (h : ∀ p p', p < N → p' < A → X p p' = Y p p')
    (hX : clPfPat k₀ rS r t N A X) : clPfPat k₀ rS r t N A Y := by sorry
