-- Prove2me | Theorems.hex_fb.hex_1b.Thm_Formalism_L2_PairingIndexBounds_PowerSeriesNecessity_cc_mem_of_K1gen
-- name    : Formalism.L2.PairingIndexBounds.PowerSeriesNecessity.cc_mem_of_K1gen
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T18:35:01.965493+00:00
-- url     : https://prove2.me/theorems/fb1ba3aa-515a-4bca-9b6d-23a9ba48dd55
-- title:
--   Power Series Necessity: cc mem of K1gen
-- statement:
--   The Power Series Necessity construction uses the cc mem of K1gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/PendingAdmissibility/LocalFDerivAdmissibility/CcMemOfK1loc.lean#L57-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/PendingAdmissibility/LocalFDerivAdmissibility/CcMemOfK1loc.lean#L57-L64

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_ca.hex_7a.Def_Formalism_LocalToGlobal_PairingIndexBounds_PendingAdmissibility_LocalFDerivAdmissibility_CcMemOfK1loc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.PowerSeriesNecessity
variable {p : ℕ} [Fact p.Prime]

theorem Formalism.L2.PairingIndexBounds.PowerSeriesNecessity.cc_mem_of_K1gen {ι : Type} [Fintype ι] {K1 : Type} [Field K1] [Algebra (K0 p) K1] {R1 : Subring K1}
    {be : MvPowerSeries (Fin 2) (K0 p)} {Th : MvPowerSeries (ι ⊕ ι) K1} (h : ExtensionGeneratorCondition p K1 R1 be Th) :
    MvPowerSeries.constantCoeff Th ∈ R1 := by sorry
