-- Prove2me | Theorems.hex_e5.hex_c6.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_io_applyWord_gen
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.io_applyWord_gen
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:13:08.954723+00:00
-- url     : https://prove2.me/theorems/e5c61250-a656-47f2-8c23-dd255878a70b
-- title:
--   Trace Integrality: io apply Word gen
-- statement:
--   The Trace Integrality construction uses the io apply Word gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/ApplyWordMemDualGen.lean#L119-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/ApplyWordMemDualGen.lean#L119-L132

import Definitions.hex_f8.hex_f3.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_ApplyWordMemDual
import Definitions.hex_2f.hex_74.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PNabla
import Definitions.hex_7d.hex_72.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_ApplyWordMemDualGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open MvPolynomial Formalism.BasicNotions Formalism.GradedWeylDivisibility Formalism.MainNotions.flipTwoThree
open Formalism.REAL (fockF)

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.io_applyWord_gen (R : Type) [CommRing R] [IsDomain R] [Infinite R] {n : ℕ} (σ : Fin n → ℕ)
    (io : ↥(dualWeyl R n n σ) →ₗ[R] MvPolynomial (Fin (n + 1) × Fin n) R) (hio2 : RowNat R σ io)
    (w : List (Fin n × Fin n × ℕ)) (f : ↥(dualWeyl R n n σ))
    (hw : applyWord R w (f : MvPolynomial (Fin n × Fin n) R) ∈ dualWeyl R n n σ) :
    io ⟨_, hw⟩ = applyWord R (liftWord w) (io f) := by sorry
