-- Prove2me | Theorems.hex_ed.hex_2b.Thm_GroundTheory_BlockD_isOpen_ker_of_pow_eq_one
-- name    : GroundTheory.BlockD.isOpen_ker_of_pow_eq_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:48:25.368129+00:00
-- url     : https://prove2.me/theorems/ed2b9d7d-a3bc-5fb5-8757-bcdd5b791e78
-- title:
--   Block D: is Open ker of pow eq one
-- statement:
--   The Block D construction uses the is Open ker of pow eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/IdeleRoots/ClassicalIdeles/FinOrdValGenProof.lean#L16-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/IdeleRoots/ClassicalIdeles/FinOrdValGenProof.lean#L16-L36

import Mathlib
import Definitions.hex_75.hex_7b.Def_Formalism_UnipotentAdelicQuotients_FinOrdValGen
import Definitions.hex_c3.hex_57.Def_GroundTheory_GlobalFields_TateThesis_HeckeChar
import Definitions.hex_87.hex_5c.Def_GroundTheory_GlobalFields_TateThesis_HeckeCharRayClass
import Definitions.hex_31.hex_2c.Def_GroundTheory_GlobalFields_Adele_WeakApproxUnits
import Definitions.hex_e4.hex_07.Def_GroundTheory_IdeleRoots_ClassicalIdeles_FinOrdValGenProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WithZero Topology
open GroundTheory.Global GroundTheory.Global.IdeleGroup
open GroundTheory GroundTheory.BlockD
variable {L : Type} [Field L] [NumberField L]

theorem GroundTheory.BlockD.isOpen_ker_of_pow_eq_one {G : Type*} [Group G] [TopologicalSpace G] (χ : G →* ℂˣ)
    (hχ : Continuous χ) {n : ℕ} (hn : 0 < n) (h : χ ^ n = 1) : IsOpen (χ.ker : Set G) := by sorry
