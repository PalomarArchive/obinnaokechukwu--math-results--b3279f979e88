# Repository instructions

## Before every commit

Complete the [required pre-commit checklist](PRE-COMMIT.md) before any local
commit, including commits you do not intend to push. If any check fails,
do not commit. The owner controls repository visibility and makes the final
Palomar registration decision.

## Git identity

**All commits to this repository must be made as `obinnaokechukwu`.**
Use this identity for both the Git author and the committer. If either identity
is different, do not commit.

Use the `obinnaokechukwu` GitHub account for pushes and repository
administration. The remote is `https://github.com/obinnaokechukwu/math-results.git`.

Before any GitHub write, verify that `gh api user --jq .login` returns
`obinnaokechukwu`. If it does not, use the correct account for the operation
before proceeding. Set the Git identity in this checkout only:

```sh
git config --local user.name obinnaokechukwu
git config --local user.email obinnaokechukwu@users.noreply.github.com
```

Do not change repository visibility. Publish only locally verified results
explicitly authorized by the owner. Do not run GitHub Actions for this repository.

## Palomar submissions

Use the same GitHub account, `obinnaokechukwu`, for Palomar verification and
submission. Do not use the `nonibytes` account or sign in through the browser
on the owner’s behalf. Verify the authenticated account before any action.

Before starting verification, obtain the owner’s approval of the exact
repository, commit SHA, Comparator configuration path, and authorization
relationship. Use Palomar’s official agent procedure. Do not add workflows to
this repository; obtain separate approval for any external CI preflight.
The owner makes the final, permanent Palomar registration decision.

## Result contents

Use [RESULT-TEMPLATE.md](RESULT-TEMPLATE.md) for every new result. Reuse its
layout and README headings when updating existing results.

Keep result directories to Lean source and files required by Lake or Palomar.
Put a script that serves one result in that result’s `scripts/` directory.
Reserve root `scripts/` for repository-wide tools. Review all scripts under
the pre-commit checklist. Do not add manuscripts, GitHub Actions workflows,
or generated build artifacts.
