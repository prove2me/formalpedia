-- Prove2me | Theorems.hex_e3.hex_8c.Thm_GlobalTheory_DatTransport_seamHom_inFr_sub
-- name    : GlobalTheory.DatTransport.seamHom_inFr_sub
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T16:40:11.398355+00:00
-- url     : https://prove2.me/theorems/e38c4bc1-35f3-501d-aa74-bd63905b5d79
-- title:
--   Dat Transport: seam Hom in Fr sub
-- statement:
--   The Dat Transport construction uses the seam Hom in Fr sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FiniteDatumInvarianceSupportTransportFrames.lean#L212-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FiniteDatumInvarianceSupportTransportFrames.lean#L212-L221

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_75.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDatumInvarianceSupportTransportFrames
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV GlobalTheory.TwU GlobalTheory.TwV
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.DatTransport
variable {D : D7} {X : Fields} (s : Seam D X) {a b : ℕ}

theorem GlobalTheory.DatTransport.seamHom_inFr_sub (f : (Fin a → D.host.E) ≃ₗ[D.host.E] (Fin a → D.host.E))
    (f' : (Fin b → D.host.E) ≃ₗ[D.host.E] (Fin b → D.host.E)) (w w' : HomE D.host.E a b) :
    seamHom s (inFr f f' (w - w')) = seamHom s (inFr f f' w) - seamHom s (inFr f f' w') := by sorry
