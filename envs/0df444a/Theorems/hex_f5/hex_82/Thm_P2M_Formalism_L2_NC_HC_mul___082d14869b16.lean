-- Prove2me | Theorems.hex_f5.hex_82.Thm_P2M_Formalism_L2_NC_HC_mul___082d14869b16
-- name    : P2M_Formalism_L2_NC_HC_mul___082d14869b16
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:58:53.122479+00:00
-- url     : https://prove2.me/theorems/f582c1d5-70ea-5d1e-9860-5c7319ba9630
-- title:
--   P2 M Formalism L2 NC HC mul   082d14869b16: P2 M Formalism L2 NC HC mul   082d14869b16
-- statement:
--   The P2 M Formalism L2 NC HC mul   082d14869b16 construction uses the P2 M Formalism L2 NC HC mul   082d14869b16 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/ChiDefs.lean#L28-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/ChiDefs.lean#L28-L28

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_e7.hex_0e.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_ChiDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.NC
variable {E : Type} [Field E] [NumberField E]

theorem P2M_Formalism_L2_NC_HC_mul___082d14869b16 (χ ψ : HC E) : (χ * ψ).χ = χ.χ * ψ.χ := by sorry

alias «Formalism».«L2».«NC».«HC».«mul_χ» := P2M_Formalism_L2_NC_HC_mul___082d14869b16

attribute [defeq] P2M_Formalism_L2_NC_HC_mul___082d14869b16
