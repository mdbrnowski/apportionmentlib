/-
Copyright (c) 2026 Michał Dobranowski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michał Dobranowski
-/
module

public meta import Apportionmentlib.Basic
public import Apportionmentlib.Basic
public import ProofWidgets.Component.HtmlDisplay

/-!
# Election widget

In this file, we define the `#election[8; [66, 67, 245, 622]]` notation. When the cursor is on such
a literal, the infoview shows the election as a table. The votes and the house size can be changed
in that table, which edits the literal in the source file.

Elections which are not literals can be displayed (but not edited) with `#html e.toHtml`.
-/

public meta section

open ProofWidgets
open Lean Elab Term

namespace Apportionmentlib

/-- Data needed to display an election as a table. -/
structure ElectionTable.Props where
  /-- The number of votes cast for each party. -/
  votes : Array ℕ
  /-- The house size. -/
  seats : ℕ
  /-- Where the votes, followed by the house size, are written in the source file. The table is
  editable iff this is present. -/
  ranges? : Option (Array Lsp.Range) := none
  deriving ToJson, FromJson

/-- A table of the votes and quotas of all parties. The quotas (see `Election.quota`) are computed
in the table itself, rounded down to four decimal places, so that they are updated while typing.
Changes are written to the source file all at once, so that the source ranges cannot get out of
date in between. -/
@[widget_module]
def ElectionTable : Component ElectionTable.Props where
  javascript := "
    import * as React from 'react'
    import { EditorContext } from '@leanprover/infoview'
    const e = React.createElement

    function Table({ votes, seats, ranges, pos }) {
      const editor = React.useContext(EditorContext)
      const saved = [...votes, seats].map(String)
      const [draft, setDraft] = React.useState(saved)
      const [sent, setSent] = React.useState(false)
      const changed = saved.some((v, i) => v !== draft[i])

      const numeric = draft.every(v => /^[0-9]+$/.test(v))
      const numbers = numeric ? draft.map(BigInt) : []
      const houseSize = numbers.at(-1)
      const total = numbers.slice(0, -1).reduce((a, b) => a + b, 0n)
      const valid = numeric && houseSize > 0n && total > 0n
      const quota = i => {
        if (!valid) return '–'
        const scaled = numbers[i] * houseSize * 10000n / total
        return `${scaled / 10000n}.${String(scaled % 10000n).padStart(4, '0')}`
      }

      const apply = async () => {
        if (!changed || !valid || sent) return
        setSent(true)
        const edits = ranges.flatMap((range, i) =>
          draft[i] === saved[i] ? [] : [{ range, newText: String(numbers[i]) }])
        try {
          await editor.api.applyEdit(
            { documentChanges: [{ textDocument: { uri: pos.uri, version: null }, edits }] })
        } catch (err) {
          setSent(false)
          throw err
        }
      }

      const cell = (tag, content) => e(tag,
        { style: { border: '1px solid', padding: '6px', textAlign: 'center' } }, content)
      const row = (header, cells) => e('tr', null, cell('th', header), ...cells)
      const number = (i, label) => cell('td', !ranges ? saved[i] : e('input', {
        type: 'number', min: 0, value: draft[i], 'aria-label': label,
        style: { width: `${Math.max(draft[i].length, 3) + 4}ch`, textAlign: 'center',
          color: 'inherit', background: 'var(--vscode-input-background, transparent)' },
        onChange: ev => setDraft(draft.with(i, ev.target.value)),
        onKeyDown: ev => { if (ev.key === 'Enter') apply() }
      }))

      return e('div', null,
        e('table', { style: { borderCollapse: 'collapse' } }, e('tbody', null,
          row('id', [...votes.map((_, i) => cell('th', i)), cell('th', 'Σ')]),
          row('votes', [...votes.map((_, i) => number(i, `votes of party ${i}`)),
            cell('td', numeric ? String(total) : '–')]),
          row('quota', [...votes.map((_, i) => cell('td', quota(i))),
            number(votes.length, 'house size')]))),
        ranges && e('button',
          { onClick: apply, disabled: !changed || !valid || sent, style: { marginTop: '6px' } },
          'Apply'))
    }

    // the key discards the draft whenever the election changes in the source file
    export default function ({ votes, seats, ranges, pos }) {
      const key = JSON.stringify([votes, seats, ranges])
      return e(Table, { key, votes, seats, ranges, pos })
    }"

/-- Renders an election as a (read-only) table of the votes and quotas of all parties, to be
displayed with `#html e.toHtml`. -/
def Election.toHtml {n : ℕ} (e : Election n) : ProofWidgets.Html :=
  .ofComponent ElectionTable { votes := e.votes.toArray, seats := e.houseSize } #[]

/-- Notation for an election with a given house size and vote distribution, as in
`#election[8; [66, 67, 245, 622]]`. Place the cursor on it to see (and edit) the election as a table
in the infoview. -/
syntax (name := electionLit) "#election[" term ";" "[" term,* "]" "]" : term

/-- The table for an election literal, provided that it consists of numerals written in the source
file. -/
private def litProps? (text : FileMap) (seats : Term) (votes : Array Term) :
    Option ElectionTable.Props := do
  return {
    votes := ← votes.mapM (·.raw.isNatLit?)
    seats := ← seats.raw.isNatLit?
    ranges? := ← (votes.push seats).mapM (text.lspRangeOfStx? · (canonicalOnly := true))
  }

@[term_elab electionLit, inherit_doc electionLit]
def elabElectionLit : TermElab := fun stx expectedType? => do
  let `(#election[$seats; [$votes,*]]) := stx | throwUnsupportedSyntax
  if let some props := litProps? (← getFileMap) seats votes then
    Widget.savePanelWidgetInfo ElectionTable.javascriptHash (Server.rpcEncode props) stx
  let term ← `(Election.mk #v[$votes,*] $seats (by decide))
  withMacroExpansion stx term <| elabTerm term expectedType?

end Apportionmentlib
