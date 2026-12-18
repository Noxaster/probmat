#!/bin/sh
set -e
exec "${PYTHON:-python3}" "$(dirname "$0")/install_fixtures.py" "$@"
