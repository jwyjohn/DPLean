# Rules for proof agents (read first)

Project: the root folder of this repository, a Lean 4 library `DPLean`
on Mathlib tag `v4.34.1` (Lean `v4.34.1`, December 2026). Your memory of Mathlib names
can be out of date. Check names in the source before you rely on them.

## Your task

Replace every `sorry` in the files assigned to you with a complete proof.

## Hard rules

1. **Check a file with** `lake env lean <path/to/File.lean>`.
   One run takes about 30 to 60 seconds. The file is correct when the command prints no
   `error` and no `declaration uses sorry` warning for it.
2. **Never run** `lake build`, `lake update`, `lake clean`, `lake exe cache`, or any command
   that writes to `.lake/`. Other agents work at the same time. The compiled `.olean`
   files of the other modules are already there and must stay as they are.
3. **Edit only your assigned files.** Other files are read-only for you.
4. **Do not change statements.** Keep every definition, theorem name, hypothesis and
   conclusion exactly as written. You may add helper lemmas and helper definitions
   (mark helpers `private` or give them clear names) in your own files, above the
   theorem that needs them.
5. If a statement is false or cannot be proved as written, **do not weaken it silently**.
   Leave that one `sorry`, and report: the exact reason (a counterexample if you have
   one) and the smallest fix you propose. Then continue with the other items.
6. No `axiom`, no `native_decide`, no `sorry` in the final file (except items reported
   under rule 5). No `set_option maxHeartbeats 0`. A moderate
   `set_option maxHeartbeats 400000 in` on one declaration is acceptable.
7. Other modules' theorems may still contain `sorry` (other agents prove them now).
   You may use them as stated. Do not copy or re-prove them.
8. A helper lemma that you add is visible only inside your file until a later rebuild.
   Do not rely on new helpers that another agent might add to another file.

## Working method

- Use scratch files for experiments: `scratch/<your-agent-name>/Foo.lean`, with
  `import DPLean.Core.<Module>` (or `import Mathlib`), checked with the same
  `lake env lean` command. Delete nothing outside your scratch folder.
- To find a Mathlib lemma: `grep -rn "lemma_name\|some pattern" .lake/packages/mathlib/Mathlib/<Area>/ | head`,
  or use `exact?`, `apply?`, `simp?`, `rw?` in a scratch file.
- Useful tactics: `gcongr`, `positivity`, `nlinarith`, `linarith`, `field_simp`, `ring`,
  `norm_num`, `simp`, `omega`, `fun_prop`, `measurability`, `aesop`.
- `ℝ≥0∞` arithmetic: prefer `ENNReal.ofReal_*` lemmas, `ENNReal.toReal`, `gcongr`,
  `ENNReal.mul_le_mul`, `add_le_add`; subtraction in `ℝ≥0∞` is truncated.
- Keep proofs readable: short comments for the main steps, lines of at most 100
  characters where practical.

## Final report (your last message)

For each assigned `sorry`: `proved` or `not proved` (with the reason and the proposed
fix). List every helper you added. State the last output of `lake env lean` for each of
your files (it must show no error; say if any `sorry` remains). State any statement that
you believe is wrong or badly designed, even if you proved it.
