-- Prove2me | Theorems.hex_e2.hex_a3.Thm_GlobalTheory_UnrOff_natCast_not_mem
-- name    : GlobalTheory.UnrOff.natCast_not_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T18:29:07.247157+00:00
-- url     : https://prove2.me/theorems/e2a3c415-7037-5dcb-9f52-2b2324e7554c
-- title:
--   Unr Off: nat Cast not mem
-- statement:
--   The Unr Off construction uses the nat Cast not mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharacterUnramifiedOffFinitePrimes.lean#L13-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharacterUnramifiedOffFinitePrimes.lean#L13-L20

import Mathlib
import Definitions.hex_60.hex_61.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelNormConstantSpec
import Definitions.hex_bf.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ContinuousCharacterFiniteOrderIntegralUnits
import Definitions.hex_ae.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonalBis
import Definitions.hex_ab.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterUnramifiedOffFinitePrimes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MvPolynomial
open scoped TensorProduct nonZeroDivisors
open GlobalTheory.SignedHC GlobalTheory.ChiGrid Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.UnrOff

theorem GlobalTheory.UnrOff.natCast_not_mem {D : D7} {S : Finset ℕ} {w : Pl D.host.E} (hw : Off S w) {N : ℕ} (hN : 0 < N)
    (hS : N.primeFactors ⊆ S) : ((N : 𝓞 D.host.E)) ∉ w.asIdeal := by sorry
