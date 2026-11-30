-- Prove2me | Theorems.hex_f5.hex_4b.Thm_Formalism_L2_Pj_pi_eq_bar_of_halfEX
-- name    : Formalism.L2.Pj.pi_eq_bar_of_halfEX
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:38:59.927132+00:00
-- url     : https://prove2.me/theorems/f54b78f8-b23f-58a2-8b1e-1c67b572a4c1
-- title:
--   Pj: pi eq bar of half EX
-- statement:
--   The Pj construction uses the pi eq bar of half EX property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/DepthTie.lean#L278-L279
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/DepthTie.lean#L278-L279

import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Definitions.hex_94.hex_f6.Def_Formalism_LocalToGlobal_ProjectiveLattices_HalfOneAddSqrtNegIsIntegral
import Definitions.hex_7c.hex_83.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthPins
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions
variable {D : D7}
variable (T : Core D) (EX : ErrX D) (Tn : ℕ+) (vd : ℕ → ℝ) (aL aF : ℕ → (D.host.E →+* ℂ) × ℕ → ℕ) (nW Dp Dm : ℕ → ℕ)

theorem Formalism.L2.Pj.pi_eq_bar_of_halfEX (h : LawsM T) (hE : HalfEX T EX) (i : Fin 2) :
    (depDataOf T EX Tn vd aL aF nW Dp Dm).pi i = barE D (EX.piG i) := by sorry
