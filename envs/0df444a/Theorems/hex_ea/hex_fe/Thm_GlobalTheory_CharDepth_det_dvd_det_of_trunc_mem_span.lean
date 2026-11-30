-- Prove2me | Theorems.hex_ea.hex_fe.Thm_GlobalTheory_CharDepth_det_dvd_det_of_trunc_mem_span
-- name    : GlobalTheory.CharDepth.det_dvd_det_of_trunc_mem_span
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:50:03.948828+00:00
-- url     : https://prove2.me/theorems/eafe12d2-ec19-5557-bcb0-9308448f383f
-- title:
--   Char Depth: det dvd det of trunc mem span
-- statement:
--   The Char Depth construction uses the det dvd det of trunc mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsFlagCharactersLeadingMinorsColength.lean#L16-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsFlagCharactersLeadingMinorsColength.lean#L16-L30

import Mathlib
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_88.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ConnectionKillsSeries
import Definitions.hex_51.hex_e3.Def_ReciprocityTheory_DualLattices_UpBrChar
import Definitions.hex_be.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsFlagCharactersLeadingMinorsColength
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF ReciprocityTheory.ChartRestriction.G.Pdiv.AvDefs
open GlobalTheory.CharDepth TensorProduct
open ReciprocityTheory.PGsh.Up
open GlobalTheory GlobalTheory.CharDepth

theorem GlobalTheory.CharDepth.det_dvd_det_of_trunc_mem_span {R : Type} [CommRing R] {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (B : Matrix (Fin n) (Fin n) R)
    (h : ∀ j, (fun a : Fin n => A a.castSucc j) ∈ Submodule.span R (Set.range fun i => fun a => B a i)) :
    B.det ∣ A.det := by sorry
