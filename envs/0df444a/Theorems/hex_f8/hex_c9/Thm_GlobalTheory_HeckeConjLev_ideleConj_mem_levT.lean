-- Prove2me | Theorems.hex_f8.hex_c9.Thm_GlobalTheory_HeckeConjLev_ideleConj_mem_levT
-- name    : GlobalTheory.HeckeConjLev.ideleConj_mem_levT
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T18:57:33.000951+00:00
-- url     : https://prove2.me/theorems/f8c9c4e8-ebba-593f-8d78-6a843283d233
-- title:
--   Hecke Conj Lev: idele Conj mem lev T
-- statement:
--   The Hecke Conj Lev construction uses the idele Conj mem lev T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CmIdeleConjMemCongruenceUnitIdelesConjPlaces.lean#L34-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CmIdeleConjMemCongruenceUnitIdelesConjPlaces.lean#L34-L44

import Mathlib
import Definitions.hex_42.hex_60.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EqOneOfMemLev
import Definitions.hex_70.hex_86.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CmIdeleConjMemCongruenceUnitIdelesConjPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host
open GlobalTheory.HeckeUnrExt
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHeckeCharacterIdele (ideleMap ideleConj finiteCompletionMap)
open GlobalTheory GlobalTheory.HeckeConjLev

theorem GlobalTheory.HeckeConjLev.ideleConj_mem_levT (E : Type) [Field E] [NumberField E] [IsCMField E]
    (T : Set (HeightOneSpectrum (𝓞 E))) (N : ℕ) (u : Ideles E) (hu : u ∈ levT E T N) :
    ideleConj (maximalRealSubfield E) E u ∈ levT E {w | ∀ w' : HeightOneSpectrum (𝓞 E),
      w'.under (𝓞 (maximalRealSubfield E)) = w.under (𝓞 (maximalRealSubfield E)) → w' ∈ T} N := by sorry
