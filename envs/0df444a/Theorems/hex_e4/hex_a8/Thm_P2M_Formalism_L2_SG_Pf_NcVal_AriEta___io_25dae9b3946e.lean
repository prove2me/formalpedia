-- Prove2me | Theorems.hex_e4.hex_a8.Thm_P2M_Formalism_L2_SG_Pf_NcVal_AriEta___io_25dae9b3946e
-- name    : P2M_Formalism_L2_SG_Pf_NcVal_AriEta___io_25dae9b3946e
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:19:03.013504+00:00
-- url     : https://prove2.me/theorems/e4a860f0-97f9-5c04-bd07-3199004d10f3
-- title:
--   P2 M Formalism L2 SG Pf Nc Val Ari Eta   io 25dae9b3946e: P2 M Formalism L2 SG Pf Nc Val Ari Eta   io 25dae9b3946e
-- statement:
--   The P2 M Formalism L2 SG Pf Nc Val Ari Eta   io 25dae9b3946e construction uses the P2 M Formalism L2 SG Pf Nc Val Ari Eta   io 25dae9b3946e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ValuationLocalVolumes/AriEta.lean#L36-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ValuationLocalVolumes/AriEta.lean#L36-L36

import Mathlib
import Definitions.hex_36.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_LocVol
import Definitions.hex_23.hex_f1.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Adelic
import Definitions.hex_85.hex_49.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_AriEta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial IsDedekindDomain NumberField IsLocalRing
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcVal Formalism.L2.SG.Pf.NcVal.AriEta
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.LocVol
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

theorem P2M_Formalism_L2_SG_Pf_NcVal_AriEta___io_25dae9b3946e (x : 𝓞 F) : ρ v (io v x) = ψo v x := by sorry

alias «Formalism».«L2».«SG».«Pf».«NcVal».«AriEta».«ρ_io» := P2M_Formalism_L2_SG_Pf_NcVal_AriEta___io_25dae9b3946e
