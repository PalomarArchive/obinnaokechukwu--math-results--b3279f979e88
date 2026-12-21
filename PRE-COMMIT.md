# Required pre-commit checklist

Run this checklist before **every local commit**, even if nothing will be
pushed. A failed check is a stop, not a reason to bypass it. Fix the issue or
leave the change uncommitted.

- [ ] **Scope:** Identify what the owner approved. Confirm every new or modified
  path belongs to that change. Inspect `git status --short` and `git diff`;
  stage explicit paths, not `git add .` or `git add -A`.
- [ ] **Identity:** Confirm both `git var GIT_AUTHOR_IDENT` and
  `git var GIT_COMMITTER_IDENT` use
  `obinnaokechukwu <obinnaokechukwu@users.noreply.github.com>`. Check the
  effective values, not just Git config. Do not commit as another identity.
- [ ] **Public-history safety:** Review every staged file as if it were already
  public. Exclude credentials, private links or filesystem paths, unpublished
  notes or drafts, internal logs, local configs, unrelated files, and generated
  build artifacts. Check what archives, PDFs, and other binary files contain
  before staging them. Keep third-party material out unless redistribution is
  authorized and the required notices are present. Deleting a file later does
  not remove it from Git history.
- [ ] **Lean-only contents:** Under `results/`, allow only Lean sources, the
  project README, and Lake or Palomar configuration listed in `.gitignore`,
  plus approved scripts in that result’s `scripts/` directory. Confirm root
  `scripts/` contains only tools shared by the repository. Review scripts as
  code; their folder is not approval. GitHub Actions workflows, manuscripts,
  and generated outputs are barred. Run the following after staging. It must
  print nothing; it checks
  the Git index and catches files force-added despite `.gitignore`:

  ```sh
  git ls-files --cached --ignored --exclude-standard -- .github/workflows/ results/
  ```

- [ ] **Repository-wide Lean layout:** Run `python3 scripts/check-lean-layout.py`
  after staging. It checks all indexed Lean files, including sibling projects,
  for module headers, symlinks, UTF-8, and file-size limits. This does not
  replace compiling the actual project or running Comparator.
- [ ] **Result template:** Confirm new and changed result folders follow
  [RESULT-TEMPLATE.md](RESULT-TEMPLATE.md). Keep draft status explicit; do
  not commit placeholder results or duplicate layouts. Verify that the root
  README links to the original problem source for each new result.
- [ ] **Paper abstract:** Include the paper’s abstract in each result README.
  Compare it with the current authorized manuscript, preserving its wording
  and mathematical claims. Formatting may change for Markdown. Do not add
  the manuscript itself just to supply the abstract.
- [ ] **Result links:** Use the same compact grouping in both READMEs:
  `Lean: Code, Palomar · Paper: Hexagon, arXiv`. Use commas within groups
  and a middle dot between groups. Omit unavailable or unverified links and
  empty groups. In the root README, put the links below the title in the
  Project cell, not in new columns or in Source. Match paper versions between
  the two READMEs. Link Palomar only to the exact public Registry entry for
  the result and its registered source commit, never to a submission,
  preflight, or private status URL.
- [ ] **Staged review:** Run `git diff --cached --name-status`,
  `git diff --cached --stat`, `git diff --cached --check`, and read the full
  `git diff --cached`. Inspect new files, renames, symlinks, binaries, and
  changes to verification or configuration. Check staged text for secrets and
  personal data. Unstage anything unexpected. Do not bypass checkpoints,
  weaken tests, or silently change theorem statements or thresholds.
- [ ] **Verification:** Run the relevant local checks. For Lean changes, build
  the selected Lake project on its pinned toolchain and check the named
  declarations. For a result marked Palomar-ready, run Comparator and verify
  the statement, allowed axioms, and honest metadata on the exact snapshot.
  Proof modules may not use `sorry`, `admit`, or new axioms to hide gaps.
  Deliberate holes belong only in the statement-only `Challenge.lean` and must
  have a proved Solution counterpart at submission. Never infer that a theorem
  or its Palomar package is complete from a partial or skipped check.
- [ ] **Release boundary:** Do not change repository visibility or register
  a result with Palomar. Start Palomar verification only for an exact snapshot
  the owner approved, following [AGENTS.md](AGENTS.md#palomar-submissions).
  Before a push, verify the origin and that `gh api user --jq .login` is
  `obinnaokechukwu`. Verify the pushed commit and files on GitHub. Do not use
  GitHub Actions on this repository or rewrite shared history.

A release-ready snapshot also needs the owner-selected root license. Palomar
scans all Lean source in the snapshot, not only the selected project.
