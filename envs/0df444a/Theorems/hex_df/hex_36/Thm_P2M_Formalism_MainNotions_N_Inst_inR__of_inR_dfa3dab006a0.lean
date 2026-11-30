-- Prove2me | Theorems.hex_df.hex_36.Thm_P2M_Formalism_MainNotions_N_Inst_inR__of_inR_dfa3dab006a0
-- name    : P2M_Formalism_MainNotions_N_Inst_inR__of_inR_dfa3dab006a0
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T21:18:41.300018+00:00
-- url     : https://prove2.me/theorems/df36474d-7bd4-4c3a-854e-0e637a3ba944
-- title:
--   P2 M Formalism Main Notions N Inst in R  of in R dfa3dab006a0: P2 M Formalism Main Notions N Inst in R  of in R dfa3dab006a0
-- statement:
--   The P2 M Formalism Main Notions N Inst in R  of in R dfa3dab006a0 construction uses the P2 M Formalism Main Notions N Inst in R  of in R dfa3dab006a0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SecondPropositionEveryLocalisation.lean#L1041-L1047
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SecondPropositionEveryLocalisation.lean#L1041-L1047

import Definitions.hex_77.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_LargeLevelLemmas
import Definitions.hex_c5.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_EndomorphismIndexBound
import Definitions.hex_26.hex_3a.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_LemmaDetPoly
import Definitions.hex_7f.hex_1c.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_BridgeDet
import Definitions.hex_82.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondPropositionEveryLocalisation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Inst
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Formalism.MainNotions.N
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂)
variable {i : N.Loc} {r : N.X i → (GE N →* GL (Fin R.nV) (N.O i))}
  {ρ : N.X i → (GE N →* GL (Fin R.r) (N.O i))} {π : N.X i} {S : IdempotentChoiceData N i}

theorem P2M_Formalism_MainNotions_N_Inst_inR__of_inR_dfa3dab006a0 (hT : ∀ f ∈ N.T i, (fun x' => f (S.p x')) ∈ S.T') {a : N.X i → MatN N i}
    (ha : InR N i r a) : InR' N r S (fun x' => a (S.p x')) := by sorry

alias «Formalism».«MainNotions».«N».«Inst».«inR'_of_inR» := P2M_Formalism_MainNotions_N_Inst_inR__of_inR_dfa3dab006a0
