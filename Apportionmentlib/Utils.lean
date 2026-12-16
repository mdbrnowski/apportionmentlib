/-
Copyright (c) 2026 Michał Dobranowski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michał Dobranowski
-/
module

import Mathlib.Data.Nat.Notation

/-!
# Utils

Utility functions and lemmas for Apportionmentlib.
-/

public section

private def padLeft (s : String) (n : ℕ) (c : Char) : String :=
  let padLen := n - s.length
  if padLen > 0 then ("".pushn c padLen) ++ s else s

/-- Formats a rational number to four decimal places. -/
def formatRat4 (r : Rat) : String :=
  let scaled := (r * 10000).floor
  let sign := if scaled < 0 then "-" else ""
  let absVal := scaled.natAbs
  let intPart := absVal / 10000
  let fracPart := absVal % 10000
  let fracStr := padLeft (toString fracPart) 4 '0'
  s!"{sign}{intPart}.{fracStr}"

/-- A vector of natural numbers has positive sum iff at least one component is positive. -/
lemma sum_pos_iff_exists_pos {n : ℕ} {v : Vector ℕ n} : 0 < v.sum ↔ ∃ i : Fin n, 0 < v[i] := by
  rw [Vector.sum_pos_iff_exists_pos_nat]
  constructor
  · intro ⟨x, hx, h_pos⟩
    obtain ⟨i, hi, rfl⟩ := Vector.mem_iff_getElem.mp hx
    exact ⟨⟨i, hi⟩, h_pos⟩
  · intro ⟨i, h_pos⟩
    exact ⟨v[i], Vector.getElem_mem i.isLt, h_pos⟩

/-- The sum of a length-4 vector equals the sum of its components. -/
lemma Vector.sum_four (v : Vector ℕ 4) : v.sum = v[0] + v[1] + v[2] + v[3] := by
  match v with
  | ⟨⟨[a, b, c, d]⟩, _⟩ => simp [Nat.add_assoc]
