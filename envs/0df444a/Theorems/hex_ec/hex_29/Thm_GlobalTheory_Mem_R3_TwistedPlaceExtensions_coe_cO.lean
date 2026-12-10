-- Prove2me | Theorems.hex_ec.hex_29.Thm_GlobalTheory_Mem_R3_TwistedPlaceExtensions_coe_cO
-- name    : GlobalTheory.Mem.R3.TwistedPlaceExtensions.coe_cO
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T12:56:50.180037+00:00
-- url     : https://prove2.me/theorems/ec29be18-128b-5666-a005-fb501dbccfc9
-- title:
--   Twisted Place Extensions: coe c O
-- statement:
--   The Twisted Place Extensions construction uses the coe c O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemZeroContentPlacesIffOverOfNonvanishing.lean#L21-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemZeroContentPlacesIffOverOfNonvanishing.lean#L21-L21

import Mathlib
import Definitions.hex_f0.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NonzeroPlacesOverPrimes
import Definitions.hex_f6.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ComplexSidePlacesIffMemNonzeroIndexPlaces
import Definitions.hex_7c.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemZeroContentPlacesIffOverOfNonvanishing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.TwistedPlaceExtensions

theorem GlobalTheory.Mem.R3.TwistedPlaceExtensions.coe_cO {K : Type} [Field K] [StarRing K] (y : 𝓞 K) : ((Formalism.DivisionValues.cO K y : 𝓞 K) : K) = star (y : K) := by sorry
