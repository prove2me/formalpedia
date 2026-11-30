-- Prove2me | Theorems.hex_f4.hex_25.Thm_GlobalTheory_Shin_NormSurj_map_incl
-- name    : GlobalTheory.Shin.NormSurj.map_incl
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:57:21.454465+00:00
-- url     : https://prove2.me/theorems/f42586b1-8bdb-559a-92c4-2364a29ebb53
-- title:
--   Norm Surj: map incl
-- statement:
--   The Norm Surj construction uses the map incl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegreeLatticePrimeScaling.lean#L17-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegreeLatticePrimeScaling.lean#L17-L21

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_d0.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisTwistedNormGLBasicPropertiesStatement
import Definitions.hex_0d.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardTwistedNormOneMulCardFixedUnitsStatement
import Definitions.hex_a6.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeLatticePrimeScaling
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
open GlobalTheory GlobalTheory.Shin GlobalTheory.Shin.NormSurj
variable {F F' : Type} [Field F] [Field F'] [Algebra F F']

theorem GlobalTheory.Shin.NormSurj.map_incl (n : ℕ) (t : F' ≃ₐ[F] F') (γ : GL (Fin n) F) :
    ((incl F F' n γ : GL (Fin n) F') : Matrix (Fin n) (Fin n) F').map t =
      ((incl F F' n γ : GL (Fin n) F') : Matrix (Fin n) (Fin n) F') := by sorry
