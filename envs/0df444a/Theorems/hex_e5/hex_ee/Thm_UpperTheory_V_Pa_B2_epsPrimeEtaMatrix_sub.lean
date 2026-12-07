-- Prove2me | Theorems.hex_e5.hex_ee.Thm_UpperTheory_V_Pa_B2_epsPrimeEtaMatrix_sub
-- name    : UpperTheory.V.Pa.B2.epsPrimeEtaMatrix_sub
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:37:49.657354+00:00
-- url     : https://prove2.me/theorems/e5ee701a-1695-53a9-99f6-c94917cf163a
-- title:
--   B2: eps Prime Eta Matrix sub
-- statement:
--   The B2 construction uses the eps Prime Eta Matrix sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/ArchimedeanH0Cards/TranslDD.lean#L34-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/ArchimedeanH0Cards/TranslDD.lean#L34-L36

import Definitions.hex_a1.hex_2c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_EpsilonEtaMatrices_MemW1IffPattern
import Definitions.hex_80.hex_93.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ArchimedeanH0Cards_TranslDD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix UpperTheory.V.Alg UpperTheory.V.W
open UpperTheory UpperTheory.V UpperTheory.V.Pa UpperTheory.V.Pa.B2
variable {A X : Type} [CommRing A] [CommRing X] [Algebra A X] {g n : ℕ}

theorem UpperTheory.V.Pa.B2.epsPrimeEtaMatrix_sub (P P' : Fin g → Matrix (Fin n) (Fin n) X) (Z Z') :
    mk2 P Z - mk2 P' Z' = mk2 (fun j => P j - P' j) (Z - Z') := by sorry
