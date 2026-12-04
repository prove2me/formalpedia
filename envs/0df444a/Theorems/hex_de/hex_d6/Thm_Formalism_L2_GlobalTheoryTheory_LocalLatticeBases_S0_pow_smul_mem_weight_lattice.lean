-- Prove2me | Theorems.hex_de.hex_d6.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_pow_smul_mem_weight_lattice
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.pow_smul_mem_weight_lattice
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T19:55:41.814245+00:00
-- url     : https://prove2.me/theorems/ded60244-feef-533a-9986-3a33b9429c90
-- title:
--   S0: pow smul mem weight lattice
-- statement:
--   The S0 construction uses the pow smul mem weight lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/DiagonalSlopes/PowSmulLatticeLeWeightLatticeTop.lean#L220-L272
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/DiagonalSlopes/PowSmulLatticeLeWeightLatticeTop.lean#L220-L272

import Definitions.hex_6e.hex_99.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLcInt
import Definitions.hex_f5.hex_f9.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_CharacterFiniteLevelZeroOfForms
import Definitions.hex_45.hex_c7.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RamifiedLatticePropsOfModel
import Definitions.hex_3c.hex_76.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_SecondBranchInclLengthOfLengths
import Definitions.hex_19.hex_a6.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocGlob
import Definitions.hex_88.hex_3b.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_PowSmulLatticeLeWeightLatticeTop
import Theorems.hex_3c.hex_0b.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_pow_smul_mem_weight_lattice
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
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
open Formalism.BasicNotions NumberField
open Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Classical
open scoped Matrix
variable (D : D7) (u : D.what₂.Word)

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.pow_smul_mem_weight_lattice (Tt : Forms0 D u) (w : D.what₂.places.Pl) (hw : OverT D u w) (hs : (D.fm u).seenP w = true)
    (v : (D.mem u).A.vT) (i : ℕ) (hi : i ≤ D.R.m) (h0 : i = 0) (n : ℕ)
    (hn : 0 ≤ (n : ℤ) + shiftOf (lamT u i) ((D.fm u).tauOf w v))
    (x : ((D.fm u).lat i).V) (hx : x ∈ ((D.fm u).lat i).L) :
    ((D.mem u).A.T : D.what₂.LL) ^ n • x ∈ (D.fm u).Bw i w v := by sorry
