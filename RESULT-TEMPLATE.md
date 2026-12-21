# Result template

Use this template for every result in this repository. Use one folder per
paper or independently submitted result. A paper's related headline theorems
can share one project; unrelated results should have separate folders. Add it
to the root README table in the order No., Date, Project, Source. Use the
next unused result number and the date the verified project was added, in
`YYYY-MM-DD` format. Keep existing numbers and dates stable. Keep the source
link short, such as author and year. Put full citations, additional sources,
and submission status in the result README. In the index’s Project cell,
write the paper title, then put the available links on a second line. Use
`<br>Lean: [Code](…), [Palomar](…) · Paper: [Hexagon](…), [arXiv](…)`
as the pattern. The Code link points to the result directory. Keep commas
within each group and a middle dot between groups. Keep external URLs the same
in both READMEs. Omit unavailable or unverified links and empty groups. Use
short labels for any other verified destinations in the appropriate group.
Do not add columns or put these links in Source.

## Project layout

```text
results/<result-slug>/
  README.md
  lean-toolchain
  lakefile.toml
  lake-manifest.json
  Challenge.lean
  Solution.lean
  comparator.json
  formalization.yaml
  <ProofNamespace>/
    ... .lean
  scripts/                    # reviewed scripts for this result only
```

- Use a stable lowercase slug. Keep the Lake project and toolchain pins in the
  result directory. A necessary `lakefile.lean` may replace `lakefile.toml`,
  but do not include both. Commit the resolved dependency manifest.
- Give every Lean source the required `module` header, except Lakefiles
  exempted by Palomar. Keep files within Palomar's current limits. The
  Challenge must be a small, auditable statement surface using only permitted
  imports; the Solution must prove the same declarations without depending on
  Challenge placeholders. The proof modules belong under their Lean namespace.
- Name the advertised declarations explicitly in `comparator.json`. Fill
  `formalization.yaml` with accurate scope, sources, provenance, automation,
  and review. Consult the [official starter](https://github.com/PalomarRegistry/PalomarTemplate)
  for the current formats. Use its conventions, not its toy code or workflows.
- Before the port is ready, commit only the verified subset of this layout.
  Do not add empty proof files, example theorems, dummy metadata, manifests
  unrelated to the real build, or a fake passing Comparator configuration.
- Do not add manuscripts, GitHub Actions workflows, or generated build outputs.
  Put approved result-specific scripts under this result’s `scripts/`.
  Reserve root `scripts/` for shared repository tools. The owner controls
  visibility and submits to Palomar; the repo-root license covers the code.

## README template

Put the abstract immediately after the title. Keep authorship in the submission
metadata rather than a separate introductory line. After the abstract, add
the same compact link line as in the index. Under **Lean:** put **Code**
for the Lean project and **Palomar** for the exact public Registry entry.
Under **Paper:** put **Hexagon** and **arXiv** for matching paper versions.
Verify the paper title, authors, and version, and verify that the Registry
entry matches this result and its registered source commit. Do not substitute
a Palomar submission, preflight, or private status URL. Omit unavailable or
unverified links and empty groups. If no public manuscript link is verified,
say so without linking an unpublished draft or substituting the original
problem source. Use these headings:

```markdown
# [Paper title]

## Abstract

[Exact paper abstract. Adapt LaTeX notation to Markdown without changing the
wording or mathematical claims.]

**Lean:** [Code](./), [Palomar](<public registry entry URL>) · **Paper:** [Hexagon](<versioned record URL>), [arXiv](<versioned abstract URL>)

## Original problem sources

[Link to the primary problem source and give its equation, problem number, or
page when available. List any additional original sources here.]

## Palomar status

[Say whether the result is in preparation or has passed local Comparator.
If published in the Registry, give the entry ID and exact registered source
commit. Name the proved statements and state what still remains. A proof
checked on an older toolchain is not evidence that the Palomar port has passed.]

## Local verification

[Give the pinned toolchain, commands actually run, and what they checked.
Mark any pending commands as pending. Use local checks, not GitHub Actions.]
```

Before committing, follow [PRE-COMMIT.md](PRE-COMMIT.md). When the owner is
ready to submit, use the public repo, exact full commit SHA, and
`results/<result-slug>/comparator.json` in [Palomar Submit](https://submit.palomar-registry.org/).
