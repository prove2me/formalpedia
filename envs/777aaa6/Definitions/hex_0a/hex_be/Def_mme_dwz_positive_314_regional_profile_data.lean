-- Prove2me | Definitions.hex_0a.hex_be.Def_mme_dwz_positive_314_regional_profile_data
-- name    : mme_dwz_positive_314_regional_profile_data
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-09-20T02:16:49.080987+00:00
-- url     : https://prove2.me/theorems/0abee72a-7f8b-4446-8e0a-ef57c03e6283
-- title:
--   Exact regional and original Z-profile data for the $T_{3,1,4}$ component
-- statement:
--   Exact rational Z-split data for the positive fourth-level constituent $T_{3,1,4}$ of $CW_5^{\otimes 4}$ (released object 164).
--
--   The Z-coordinate of $(3,1,4)$ is $k = 4$, so each coarse Z-block splits its index as $(k_1, 4-k_1)$ and a profile records the frequencies of the left grade $k_1$. The three regional profiles are the coarse-Z marginals of the public recursive witnesses for this consumer, each over denominator $10^{15}$. The regional weights are the released rotation proportions rounded half-up to $10^{15}$ (the integers below); they sum to $1000000000000001$, so the exact normalized weights are those integers over $1000000000000001$.
--
--   The parent profile over $1000000000000001000000000000000$ is the exact weighted mixture
--
--   $$\text{count}_{\text{parent}}(a) \;=\; \sum_{r} \text{count}_r(a)\,\cdot\,W_r ,$$
--
--   which is the original profile of the released object, not a canonicalized child profile. The equality is checked by kernel arithmetic in the companion regional-restriction theorem.
-- source:
--   Duan, Wu, and Zhou, Faster Matrix Multiplication via Asymmetric Hashing, arXiv:2210.10173v5, Definition 3.9 (printed pp. 23-24) and Section 7, Claim 7.1. Released data power4_dup_2.371919.mat (SHA256 2aa5713eb352bc94c939d340743c4107b42d274c9fa2058ff879cd7603142aeb), object 164, rationalized by round-half-up to denominator 10^15 then exact normalization, with regional profiles the coarse-Z marginals of the public recursive witnesses in mme_dwz_fourth_rational_recursive_entropy_data.

import Definitions.hex_11.hex_90.Def_mme_dwz_prescribed_z_split_value
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

open MME.DWZRestrictedValue BigOperators
set_option autoImplicit false
set_option warningAsError true

namespace MME.DWZPositiveComponent314

/-- Original object-164 parent profile of the canonical (3, 1, 4) constituent, not a
canonicalized child profile. It is the exact regional mixture below. -/
def parentProfile : IntegerZSplitProfile 5 where
  denominator := 1000000000000001000000000000000
  denominator_pos := by norm_num
  count := ![15442111259735528446588818, 72089780959954447101076181171, 855789542616644895197308058847, 72089792175889484855635137262, 15442136252437317534033902]
  count_sum := by norm_num [Fin.sum_univ_succ]

def region0 : IntegerZSplitProfile 5 where
  denominator := 1000000000000000
  denominator_pos := by norm_num
  count := ![15556061502, 73939266931267, 852090342419031, 73939278499934, 15556088266]
  count_sum := by norm_num [Fin.sum_univ_succ]

def region1 : IntegerZSplitProfile 5 where
  denominator := 1000000000000000
  denominator_pos := by norm_num
  count := ![15294695283, 69768771148550, 860431857527504, 69768781910113, 15294718550]
  count_sum := by norm_num [Fin.sum_univ_succ]

def region2 : IntegerZSplitProfile 5 where
  denominator := 1000000000000000
  denominator_pos := by norm_num
  count := ![145919934779001, 229593233591023, 248602979683805, 229980349317826, 145903502628345]
  count_sum := by norm_num [Fin.sum_univ_succ]

def regionalProfile : Fin 3 → IntegerZSplitProfile 5 := ![region0, region1, region2]

/-- Released object-164 rotation weights rounded half-up to 10^15; they sum to 1000000000000001, so the
exact normalized weights are these integers over 1000000000000001. -/
def regionalWeight : Fin 3 → ℕ := ![556530395382917, 443469591199200, 13417884]

end MME.DWZPositiveComponent314


