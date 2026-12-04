-- Prove2me | Theorems.hex_ec.hex_ee.Thm_P2M_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_frobenius_no_kernel_of_hecke_ramified__fb023a999138
-- name    : P2M_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_frobenius_no_kernel_of_hecke_ramified__fb023a999138
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:58:11.084419+00:00
-- url     : https://prove2.me/theorems/eceea1c2-ded4-5857-88dc-b60f943efad5
-- title:
--   P2 M Formalism L2 Global Theory Theory Local Lattice Bases frobenius no kernel of hecke ramified  fb023a999138: P2 M Formalism L2 Global Theory Theory Local Lattice Bases frobenius no kernel of hecke
-- statement:
--   The P2 M Formalism L2 Global Theory Theory Local Lattice Bases frobenius no kernel of hecke ramified  fb023a999138 construction uses the P2 M Formalism L2 Global Theory Theory Local Lattice Bases frobenius no kernel of hecke ramified  fb023a999138 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/FrobeniusNoKernelOfHeckeRamified.lean#L423-L436
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/FrobeniusNoKernelOfHeckeRamified.lean#L423-L436

import Definitions.hex_f1.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PSplitT
import Definitions.hex_7a.hex_04.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiamondPreservesForms
import Definitions.hex_fc.hex_b1.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiamondCommDistinctPlaces
import Definitions.hex_eb.hex_f1.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_FrobeniusIdentitiesNoKernelOfClauses
import Definitions.hex_ca.hex_23.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_FrameTranslate
import Definitions.hex_dd.hex_c5.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_EqOneOfCoprimeTorsionTwoPrimes
import Definitions.hex_d3.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_FrobeniusNoKernelOfHeckeRamified
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical Finset
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG
variable {D : D7} {u : D.what₂.Word}
variable {D : D7} {u : D.what₂.Word}

theorem P2M_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_frobenius_no_kernel_of_hecke_ramified__fb023a999138
    (h : ∀ (D : D7) (u : D.what₂.Word) (Tf : FormsTied D u), ChiFin Tf → Formalism.MainNotions.product_first_zeroth_parts.HidaSetting D u →
      DnDilLoc Tf ∧ ∀ i, i ≤ D.R.m → ∀ v,
        (∀ φ ∈ Formalism.MainNotions.product_first_zeroth_parts.MramI D u i, Formalism.MainNotions.product_first_zeroth_parts.Dop D u i v φ ∈ Formalism.MainNotions.product_first_zeroth_parts.MramI D u i) ∧
        (∀ φ ∈ Formalism.MainNotions.product_first_zeroth_parts.MramI D u i,
          Formalism.MainNotions.product_first_zeroth_parts.Uop D u i v (Formalism.MainNotions.product_first_zeroth_parts.Dop D u i v φ) = ((D.mem u).A.T : ℂ) ^ (D.R.N i - 1) • φ) ∧
        (∀ φ ∈ (D.fm u).Fi i, ∀ ψ ∈ (D.fm u).Fi i,
          (D.fm u).ipC i (Formalism.MainNotions.product_first_zeroth_parts.Uop D u i v φ) ψ = (D.fm u).ipC i φ (Formalism.MainNotions.product_first_zeroth_parts.Dop D u i v ψ))) :
    FrobeniusNoKernelFamily := by sorry

alias «Formalism».«L2».«GlobalTheoryTheory».«LocalLatticeBases».«frobenius_no_kernel_of_hecke_ramified'» := P2M_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_frobenius_no_kernel_of_hecke_ramified__fb023a999138
