-- Prove2me | Theorems.hex_db.hex_85.Thm_Couret_InterIA_SingletonNecessity_mixedChunk28_valid
-- name    : Couret.InterIA.SingletonNecessity.mixedChunk28_valid
-- status  : Proved
-- author  : @alexcour
-- created : 2026-11-08T20:57:39.451335+00:00
-- url     : https://prove2.me/theorems/db85ac6c-4d92-4b33-92bb-f89d3fc98c24
-- title:
--   Validity of the mixed integer relation certificates in block 28
-- statement:
--   Let B be the fixed 64-record list Couret.InterIA.SingletonNecessity.mixedChunk28 in MatchingCertificateData; its first and last stored index lists are [0, 3, 5, 2, 6, 1, 4] and [0, 3, 1, 5, 6, 4, 2], respectively. A certificate is a record (p,i,j,α), where p is a list of natural numbers, i,j are natural numbers, and α is a list of integers. Work in the additive group ℤ⁶, with standard basis e₀,…,e₅. Put ℓ₀=0 and ℓₖ=eₖ₋₁ for 1≤k≤6. Define the ordered seven-term lists L=(e₀,e₁,e₂,e₀+e₁,e₀+e₂,e₁+e₂,2e₀) and R=(e₃,e₄,e₅,e₃+e₄,e₃+e₅,e₄+e₅,2e₃). For a stored p=(p₀,…,p₆), define the ordered relation list r by concatenating (2(e₀−e₁),2(e₃−e₄),2(e₂−e₅)) with (Lₜ−Rₚₜ) for t=0,…,6 in increasing order; indices into L and R are zero-based. Every stored p has seven entries in {0,…,6}, so this gives ten relation rows with no out-of-range lookup. Then every certificate (p,i,j,α) in B passes valid true: i<j<7, the length of α equals the length of r (ten), and the integer vector identity ∑ₛ₌₀⁹ αₛrₛ=ℓᵢ−ℓⱼ holds in ℤ⁶. Equivalently, B.all (valid true)=true. These are all the checks in valid true; it performs no separate permutation or permutation-coverage test. The statement concerns this fixed list and has no variable input or additional hypothesis.
-- source:
--   Alexandre Couret, Couret — Additive reconstruction: STROBO-4, singleton collisions and RECOH formal proof artifacts, https://zenodo.org/records/23980513; archive COURET_MATHEMATIQUES_20261105.zip, SHA-256 19a3b59aee930df74cab79c27b29e014843bd17179a26fef1261ed6b5a651ab7; file source-tree/research/interia/abelian-singleton-necessity-20261104/formal/MatchingCertificateData.lean, lines 2798–2798; source file SHA-256 281f2db6030f883e89d5aa00658e16116a8de5187f3c58c3d03bf50c9b44685c; theorem Couret.InterIA.SingletonNecessity.mixedChunk28_valid

import Definitions.hex_8a.hex_d5.Def_Couret_MatchingCertificateData_656be71337d8
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Basic
import Mathlib.Data.List.Permutation
import Definitions.hex_ef.hex_e1.Def_Couret_MatchingCertificateCore_fbb5abd3e874

set_option autoImplicit false

set_option maxRecDepth 1000000

set_option maxHeartbeats 20000000

namespace Couret.InterIA.SingletonNecessity

theorem mixedChunk28_valid : mixedChunk28.all (valid true) = true := by sorry
















































































































































































































end Couret.InterIA.SingletonNecessity
